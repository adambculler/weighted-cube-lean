import Components
import CubeParity

noncomputable section
open Neighbor Component CubeParity
namespace Profile

def Cover (w : List Rat) (S C : Finset (Neighbor.Vertex w)) : Prop :=
  ∀ x y, Component.retained w S x y → x ∈ C ∨ y ∈ C

variable {w z p : List Rat}

def HasProfile (t : Layout w z p) (S : Finset (Vertex w)) (s : Vertex z → ℕ) : Prop :=
  ∀ c, (fiber t S c).card = s c

def excess (p : List Rat) {ι : Type} [Fintype ι] (s : ι → ℕ) : ℕ :=
  ∑ c, (s c - 2 ^ p.length / 2)

/-- Only this local estimate is needed from the lower-bound argument. -/
def LocalBound (p : List Rat) : Prop :=
  ∀ U D : Finset (Vertex p), Cover p U D → U.card - 2 ^ p.length / 2 ≤ D.card

theorem cover_iff (t : Layout w z p) (S C : Finset (Vertex w)) :
    Cover w S C ↔ ∀ c, Cover p (fiber t S c) (fiber t C c) := by
  constructor
  · intro h c x y he
    rw [mem_fiber, mem_fiber]
    exact h _ _ ((retained_iff t S c c x y).mpr ⟨rfl, he⟩)
  · intro h v u
    have aux : ∀ c d x y, retained w S (embed t c x) (embed t d y) →
        embed t c x ∈ C ∨ embed t d y ∈ C := by
      intro c d x y he
      obtain ⟨rfl, he'⟩ := (retained_iff t S c d x y).mp he
      simpa only [mem_fiber] using h c x y he'
    simpa only [embed_coords] using aux (coords t v).1 (coords t u).1
      (coords t v).2 (coords t u).2

theorem cover_lower (t : Layout w z p) (lower : LocalBound p)
    {S C : Finset (Vertex w)} {s : Vertex z → ℕ} (hs : HasProfile t S s)
    (hc : Cover w S C) : excess p s ≤ C.card := by
  rw [← sum_card_fiber t C]
  apply Finset.sum_le_sum
  intro c _
  rw [← hs c]
  exact lower _ _ ((cover_iff t S C).mp hc c)

/-- Keep up to half the vertices on the even side. The selected odd vertices
cover all positive internal edges, hence also all retained edges. -/
theorem parity_cover (hp : 0 < energy p) (k : ℕ) (hk : k ≤ 2 ^ p.length) :
    ∃ U D : Finset (Vertex p), U.card = k ∧ D ⊆ U ∧ Cover p U D ∧
      D.card = k - 2 ^ p.length / 2 := by
  have hhalf : (side p false).card = 2 ^ p.length / 2 := by
    rw [card_side hp, card_vertex]
  have hsum : (side p true).card + (side p false).card = 2 ^ p.length := by
    simpa [side, card_vertex] using Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun x => parity p x = true)
  obtain ⟨A, ha, ca⟩ := Finset.exists_subset_card_eq (s := side p false)
    (min_le_right k (side p false).card)
  obtain ⟨D, hd, cd⟩ := Finset.exists_subset_card_eq (s := side p true)
    (show k - 2 ^ p.length / 2 ≤ (side p true).card by omega)
  have dis : Disjoint A D := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    exact Bool.false_ne_true ((mem_side.mp (ha hx)).symm.trans (mem_side.mp (hd hy)))
  refine ⟨A ∪ D, D, ?_, Finset.subset_union_right, ?_, cd⟩
  · rw [Finset.card_union_of_disjoint dis, ca, cd, hhalf]
    omega
  · rintro x y ⟨hx, hy, ⟨i, hi, rfl⟩, _⟩
    by_cases h : x ∈ D
    · exact Or.inl h
    right
    have even := mem_side.mp (ha ((Finset.mem_union.mp hx).resolve_right h))
    apply (Finset.mem_union.mp hy).resolve_left
    intro h'
    have bad := mem_side.mp (ha h')
    simp [parity_flip_pos hi, even] at bad

/-- Simultaneous realization with one cover inside the chosen set. -/
theorem attain (t : Layout w z p) (hw : 0 < energy w) (s : Vertex z → ℕ)
    (hs : ∀ c, s c ≤ 2 ^ p.length) :
    ∃ S C : Finset (Vertex w), HasProfile t S s ∧ C ⊆ S ∧ Cover w S C ∧
      C.card = excess p s := by
  rw [energy_eq t] at hw
  choose U D hU hsub hcov hD using fun c => parity_cover hw (s c) (hs c)
  refine ⟨assemble t U, assemble t D, ?_, ?_, ?_, ?_⟩
  · intro c
    rw [fiber_assemble, hU]
  · intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub _ (Finset.mem_filter.mp hv).2⟩
  · apply (cover_iff t _ _).mpr
    intro c
    rw [fiber_assemble, fiber_assemble]
    exact hcov c
  · rw [← sum_card_fiber t]
    apply Finset.sum_congr rfl
    intro c _
    rw [fiber_assemble, hD]

/-- Minimum over all placements with the given profile and all their covers. -/
theorem minimum (t : Layout w z p) (hw : 0 < energy w) (lower : LocalBound p)
    (s : Vertex z → ℕ) (hs : ∀ c, s c ≤ 2 ^ p.length) :
    IsLeast {n : ℕ | ∃ S C : Finset (Vertex w), HasProfile t S s ∧ Cover w S C ∧ C.card = n}
      (excess p s) := by
  obtain ⟨S, C, hS, _, hC, hcard⟩ := attain t hw s hs
  refine ⟨⟨S, C, hS, hC, hcard⟩, ?_⟩
  rintro _ ⟨T, D, hT, hD, rfl⟩
  exact cover_lower t lower hT hD

end Profile
end
#print axioms Profile.cover_iff
#print axioms Profile.cover_lower
#print axioms Profile.parity_cover
#print axioms Profile.attain
#print axioms Profile.minimum
