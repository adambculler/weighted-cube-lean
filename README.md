# Disjoint heavy edges in weighted hypercubes

Adam Blake Culler · Lean 4.35.0

Open `Final.lean` for the three results. For nonnegative rational coordinate weights with positive energy, an edge qualifies when it has positive weight and the product of its endpoint degrees is at least the sum of squared coordinate weights. Degrees use the original selected set.

- `FinalCube.matching`: selecting at least half the vertices plus k guarantees k disjoint qualifying edges.
- `FinalCube.sharpness`: for every feasible k there is a placement whose maximum matching has size k.
- `FinalCube.profile_minimum`: prescribe the counts in the components formed by ignoring zero-weight edges. The least attainable maximum matching size is the sum of the positive excesses over half of each component.

`FinalCube.bound_of_cover` supplies the cover inequality used by all three results. The formal argument uses a padded version of Hall’s theorem. The formalization does not establish historical priority.

## Check the proof

Use Bash, elan, and GNU sha256sum. From the extracted directory:

```sh
sha256sum -c SHA256SUMS
(cd receipts/offline-replay && sha256sum -c receipt.sha256)
```

With an existing matching Mathlib dependency tree, including its transitive dependencies, run:

```sh
CUBE_DEP_LIBS="/path/to/.lake/packages/*/.lake/build/lib/lean" bash verify.sh
```

For a fresh setup, with internet access and elan installed, the intended steps are `lake update`, `lake exe cache get`, then `bash verify.sh`. The included receipt covers the cached-dependency route only. Lean and Mathlib versions are pinned in `lean-toolchain` and `lakefile.toml`.

The script compiles the project modules in dependency order, treats warnings as errors, prints theorem types and dependencies, and checks for `sorryAx`. Inspect `runs/replay.*/check.log` for the exact output. Only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` appear in the final results.
