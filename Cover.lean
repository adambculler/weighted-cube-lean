import Mathlib
import Neighbor
import HeavyEdge

/-! ## §Cover — vertex-cover lower bound for the heavy-edge graph (paper.md §3).

This file formalizes the first mathematical step of the proof of Theorem 1 in
`weighted-cube/paper.md` §3 ("From one edge to a matching"):

  *Let H be the retained graph on S. Every vertex cover of H has size at least k.*

Concretely: write `n = w.length`, `E = energy w`, and call an edge `xy` with
`y = flipAt i w x` and `0 < weightAt i w` **retained in S** when
`energy w ≤ degT S x * degT S y` (degrees computed in the original selected set
S, before any deletion — the paper's §1 convention). Then every vertex cover
`C ⊆ S` of the retained graph satisfies

    |S| ≤ |C| + 2^(n-1),      i.e.   |C| ≥ |S| - 2^(n-1).

In the paper's notation, if `|S| = 2^(n-1) + k`, every cover has `≥ k` vertices;
combined with the (not yet formalized) König direction for the retained graph
this yields `ν(S) ≥ k`.

Proof route (paper §3, first paragraph): suppose a cover `C` were smaller than
the bound. Delete it: `T := S \ C` then has `|T| > 2^(n-1)`, so the checked
heavy-edge lemma `HeavyEdge.exists_heavy_edge` produces a positive-weight edge
inside T with `E ≤ d_T(x) d_T(y)`. Degree monotonicity (`T ⊆ S`, nonnegative
weights) lifts the product bound to S: `E ≤ d_S(x) d_S(y)`, so the edge is
retained in S — but both endpoints lie outside C, contradicting that C covers.

### Assumptions and conventions (stated explicitly)
- Weights `w : List Rat` are entrywise nonnegative (`hw`) and `E > 0` (`hE`).
  Both match the checked `HeavyEdge.exists_heavy_edge`; with all weights zero no
  positive edge exists, so some positivity assumption is necessary.
- Degrees are always computed in the *original* set (S for the retained graph),
  never after deletion or matching — paper §1: "All degrees refer to the original
  induced cube on S".
- A vertex cover means a subset `C ⊆ S` meeting every retained edge; both
  endpoints of a retained edge lie in S by construction.
- The hypothesis `hcov` is phrased per oriented pair `(x, i)`; this covers every
  undirected retained edge `{x, y}` (apply it to the orientation with
  `y = flipAt i w x`).
- Endpoint distinctness `x ≠ y` is not needed here: it follows from
  `0 < weightAt i w ∧ y = flipAt i w x` but is only required for matching.

### Scope
The last two auxiliary bounds require a stronger hypothesis than ordinary
induced-edge coverage: they do not explicitly require the flipped endpoint
in S. FinalCube.bound_of_cover uses exists_retained_edge_of_card_gt instead,
retaining both membership conditions. See Final.lean for the general result.
-/

noncomputable section

open Finset Neighbor HeavyEdge

namespace Cover

variable {w : List Rat}

/-- **Degree monotonicity.** With nonnegative weights, a subset never has larger
weighted degree: `T ⊆ U` implies `degT T x ≤ degT U x` for every vertex `x`.
This is the paper's "Nonnegativity gives d_S ≥ d_T at both ends". -/
theorem degT_le_degT_of_subset (hw : ∀ a ∈ w, 0 ≤ a) {T U : Finset (Vertex w)}
    (hTU : T ⊆ U) (x : Vertex w) : degT T x ≤ degT U x := by
  refine sum_le_sum fun i _ => ?_
  by_cases hT : flipAt i w x ∈ T
  · rw [ite_eq_left hT, ite_eq_left (hTU hT)]
  · rw [ite_eq_right hT]
    by_cases hU : flipAt i w x ∈ U
    · rw [ite_eq_left hU]
      exact weightAt_nonneg w i hw
    · rw [ite_eq_right hU]

/-- **`exists_heavy_edge` applied after deletion (subset form).** If `T ⊆ S` still
holds more than half the cube, then inside T there is a positive-weight flip edge
whose endpoint-degree product is at least E *in the larger set S* — i.e. a vertex
of S carrying a retained edge with other endpoint also in T. Derived by lifting
the `T`-degree bound of the checked heavy-edge lemma through degree monotonicity. -/
theorem exists_retained_edge_of_card_gt (hw : ∀ a ∈ w, 0 ≤ a) (hE : 0 < energy w)
    {S T : Finset (Vertex w)} (hTS : T ⊆ S) (hT : T.card > 2 ^ (w.length - 1)) :
    ∃ (x : Vertex w) (i : Nat), x ∈ T ∧ flipAt i w x ∈ T ∧ 0 < weightAt i w ∧
      energy w ≤ degT S x * degT S (flipAt i w x) := by
  obtain ⟨x, y, i, hxT, hyT, hxy, hi0, hdeg⟩ := exists_heavy_edge w hw hE T hT
  refine ⟨x, i, hxT, ?_, hi0, ?_⟩
  · rw [← hxy]; exact hyT
  · calc energy w ≤ degT T x * degT T y := hdeg
      _ ≤ degT S x * degT S y :=
        mul_le_mul (degT_le_degT_of_subset hw hTS x) (degT_le_degT_of_subset hw hTS y)
          (degT_nonneg w hw T y) (degT_nonneg w hw S x)
      _ = degT S x * degT S (flipAt i w x) := by rw [hxy]

/-- **Vertex-cover lower bound for the heavy-edge graph (paper §3, Theorem 1 step).**
Let `S` be any selected set and `C ⊆ S` a vertex cover of its retained graph:
every positive-weight flip edge inside S with endpoint-degree product (in S) at
least E has an endpoint in C. Then

    |S| ≤ |C| + 2^(n-1),   n = w.length.

Equivalently, deleting fewer than `|S| - 2^(n-1)` vertices can never destroy all
retained edges: the remainder would still exceed half the cube and would contain
a heavy edge (`exists_heavy_edge` after deletion), which degree monotonicity
lifts back to a retained edge of S missed by C. -/
theorem vertex_cover_ge_excess (hw : ∀ a ∈ w, 0 ≤ a) (hE : 0 < energy w)
    (S C : Finset (Vertex w)) (hC : C ⊆ S)
    (hcov : ∀ (x : Vertex w) (i : Nat), x ∈ S → 0 < weightAt i w →
      energy w ≤ degT S x * degT S (flipAt i w x) → x ∈ C ∨ flipAt i w x ∈ C) :
    S.card ≤ C.card + 2 ^ (w.length - 1) := by
  classical
  by_contra h
  rw [not_le] at h  -- h : C.card + 2^(w.length-1) < S.card
  let T : Finset (Vertex w) := S \ C
  have hCS : C ∩ S = C := by
    ext x
    simp only [mem_inter]
    exact ⟨And.left, fun hx => ⟨hx, hC hx⟩⟩
  have hcardT : T.card = S.card - C.card := by
    dsimp only [T]
    rw [card_sdiff, hCS]
  have hT : T.card > 2 ^ (w.length - 1) := by omega
  obtain ⟨x, i, hxT, hflT, hi0, hbig⟩ :=
    exists_retained_edge_of_card_gt hw hE
      (show S \ C ⊆ S from fun y hy => (mem_sdiff.mp hy).1) hT
  have hxS : x ∈ S := (mem_sdiff.mp hxT).1
  have hxc : x ∉ C := (mem_sdiff.mp hxT).2
  have hfc : flipAt i w x ∉ C := (mem_sdiff.mp hflT).2
  cases hcov x i hxS hi0 hbig with
  | inl hx => exact hxc hx
  | inr hf => exact hfc hf

/-- **Paper form of the bound.** If `|S| = 2^(n-1) + k` then every vertex cover of
the retained graph on S has at least `k` vertices (paper §3, Theorem 1 step). -/
theorem cover_ge_excess_of_card (hw : ∀ a ∈ w, 0 ≤ a) (hE : 0 < energy w)
    (S C : Finset (Vertex w)) (hC : C ⊆ S) (k : Nat)
    (hcov : ∀ (x : Vertex w) (i : Nat), x ∈ S → 0 < weightAt i w →
      energy w ≤ degT S x * degT S (flipAt i w x) → x ∈ C ∨ flipAt i w x ∈ C)
    (hS : S.card = 2 ^ (w.length - 1) + k) : k ≤ C.card := by
  have hbound := vertex_cover_ge_excess hw hE S C hC hcov
  rw [hS] at hbound
  omega

end Cover

#print axioms Cover.degT_le_degT_of_subset
#print axioms Cover.exists_retained_edge_of_card_gt
#print axioms Cover.vertex_cover_ge_excess
#print axioms Cover.cover_ge_excess_of_card
#check @Cover.vertex_cover_ge_excess
#check @Cover.cover_ge_excess_of_card