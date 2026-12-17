#!/usr/bin/env bash
# Portable replay verification for the cube proof source package.
#
# Compiles every module in dependency order with warnings-as-errors and
# single-threaded Lean, verifies source hashes, and gates on sorryAx.
# Mirrors the frozen strict replay (strict.uSZN8J) without host paths.
#
# Dependency olean directories are located as follows:
#   1. $CUBE_DEP_LIBS — colon-separated list of directories or globs holding
#      built dependency libraries (offline/cached Mathlib trees); or
#   2. default: .lake/packages/*/.lake/build/lib/lean relative to this package,
#      populated by `lake update` followed by `lake exe cache get` (internet)
#      or `lake build`.
set -euo pipefail
cd "$(dirname "$0")"

TOOLCHAIN="$(tr -d '[:space:]' < lean-toolchain)"
MODULES=(Neighbor SupportedSignal HeavyEdge Cover Components CoverMatching \
         CubeParity Sharpness Integration Profile Capstone Audit Final)

roots=()
if [ -n "${CUBE_DEP_LIBS:-}" ]; then
  IFS=: read -ra entries <<< "$CUBE_DEP_LIBS"
  for e in "${entries[@]}"; do
    for g in $e; do
      [ -d "$g" ] && roots+=("$g")
    done
  done
else
  for g in .lake/packages/*/.lake/build/lib/lean; do
    [ -d "$g" ] && roots+=("$g")
  done
fi
if [ "${#roots[@]}" -eq 0 ]; then
  echo "ERROR: no dependency olean directories found." >&2
  echo "On a fresh machine run: lake update && lake exe cache get" >&2
  echo "(internet required once). For offline replay against an existing built" >&2
  echo "dependency tree, set CUBE_DEP_LIBS to a colon-separated list of" >&2
  echo "directories or globs, e.g.:" >&2
  echo '  CUBE_DEP_LIBS="/path/to/packages/*/.lake/build/lib/lean" ./verify.sh' >&2
  exit 1
fi

export LEAN_PATH="$PWD:$(IFS=:; printf '%s' "${roots[*]}")"
export LEAN_NUM_THREADS=1

mkdir -p runs
r="$(mktemp -d runs/replay.XXXXXX)"
echo "run dir: $r"
(
  trap 'printf "EXIT=%s\n" "$?"; date -Is' EXIT
  date -Is
  printf 'TOOLCHAIN=%s\n' "$TOOLCHAIN"
  printf 'Using local dependency libraries.\n'
  lean +"$TOOLCHAIN" -j1 --version
  sha256sum "${MODULES[@]/%/.lean}" verify.sh README.md lakefile.toml \
            lake-manifest.json lean-toolchain | tee "$r/SHA256SUMS"
  set -x
  for m in "${MODULES[@]}"; do
    lean +"$TOOLCHAIN" -j1 -DwarningAsError=true -o "$m.olean" "$m.lean"
  done
  set +x
  sha256sum -c "$r/SHA256SUMS"
) > "$r/check.log" 2>&1

if grep -q sorryAx "$r/check.log"; then
  echo "FAIL: sorryAx found in $r/check.log" >&2
  exit 1
fi
(cd "$r" && sha256sum check.log SHA256SUMS > receipt.sha256 && sha256sum -c receipt.sha256)
echo "PASS: all modules compiled, hashes verified, no sorryAx. Receipt: $r/receipt.sha256"