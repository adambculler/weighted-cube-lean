import Components
import CoverMatching
import Sharpness

open Neighbor Finset CubeParity
namespace Integrated

def Cover (w : List Rat) (S C : Finset (Neighbor.Vertex w)) : Prop :=
  ∀ x y, Component.retained w S x y → x ∈ C ∨ y ∈ C

variable {w : List Rat} {S C : Finset (Vertex w)} {k : ℕ}

private theorem flip_twice (i : ℕ) (x : Vertex w) : flipAt i w (flipAt i w x) = x := by
  induction w generalizing i with
  | nil => exact Subsingleton.elim _ _
  | cons a w ih =>
    cases i with
    | zero => simp [flipAt]
    | succ i => simp [flipAt, ih i]

theorem retained_symm {x y : Vertex w} (h : Component.retained w S x y) :
    Component.retained w S y x := by
  obtain ⟨hx, hy, ⟨i, hi, rfl⟩, hd⟩ := h
  exact ⟨hy, hx, ⟨i, hi, flip_twice i x⟩, by rw [mul_comm]; exact hd⟩

/-- No sign, dimension or energy hypothesis is needed for extraction. -/
theorem matching_of_cover_bound (bound : ∀ C, Cover w S C → k ≤ C.card) :
    ∃ M : Finset (Vertex w × Vertex w), k ≤ M.card ∧ Matching M ∧
      ∀ e ∈ M, Component.retained w S e.1 e.2 := by
  have lr : Disjoint (side w false) (side w true) := by
    exact disjoint_left.mpr fun _ hx hy =>
      Bool.false_ne_true ((mem_side.mp hx).symm.trans (mem_side.mp hy))
  have oriented : ∀ C : Finset (Vertex w),
      (∀ x ∈ side w false, ∀ y ∈ side w true, Component.retained w S x y →
        x ∈ C ∨ y ∈ C) → k ≤ C.card := by
    intro C hc
    apply bound
    intro x y h
    obtain ⟨i, hi, hxy⟩ := h.2.2.1
    have hp := parity_flip_pos hi x
    rw [hxy] at hp
    cases hx : parity w x with
    | false => exact hc x (mem_side.mpr hx) y (mem_side.mpr (by simp [hp, hx])) h
    | true => exact (hc y (mem_side.mpr (by simp [hp, hx])) x (mem_side.mpr hx)
        (retained_symm h)).symm
  obtain ⟨M, hk, he, hf, hs, cross⟩ := CoverMatching.matching_of_cover_bound lr oriented
  refine ⟨M, hk, ?_, fun e h => (he e h).2.2⟩
  intro e h f g eq
  rcases eq with a | a | a | a
  · exact hf h g a
  · exact (cross e h f g a).elim
  · exact (cross f g e h a.symm).elim
  · exact hs h g a

/-- Choose a covered endpoint; the choice is injective even for mixed orientations. -/
theorem matching_le_cover {M : Finset (Vertex w × Vertex w)} (hm : Matching M)
    (he : ∀ e ∈ M, Component.retained w S e.1 e.2) (hc : Cover w S C) : M.card ≤ C.card := by
  classical
  let pick := fun e : Vertex w × Vertex w => if e.1 ∈ C then e.1 else e.2
  apply card_le_card_of_injOn pick
  · intro e h
    unfold pick
    split
    · assumption
    · exact (hc _ _ (he e h)).resolve_left (by assumption)
  · intro e h f g eq
    apply hm e h f g
    unfold pick at eq
    split_ifs at eq <;> tauto

theorem matching_iff_cover_bound :
    (∃ M : Finset (Vertex w × Vertex w), k ≤ M.card ∧ Matching M ∧
      ∀ e ∈ M, Component.retained w S e.1 e.2) ↔ (∀ C, Cover w S C → k ≤ C.card) := by
  constructor
  · rintro ⟨M, hk, hm, he⟩ C hc
    exact hk.trans (matching_le_cover hm he hc)
  · exact matching_of_cover_bound

/-- Conditional on the pending cover bound at this size only. One set realizes
both an exact maximum retained matching and an exact minimum cover. -/
theorem exact_sharpness_of_cover_bound (h : 0 < energy w) (k : ℕ)
    (hk : k ≤ Fintype.card (Vertex w) / 2)
    (bound : ∀ T : Finset (Vertex w), T.card = Fintype.card (Vertex w) / 2 + k →
      ∀ C, Cover w T C → k ≤ C.card) :
    ∃ A T : Finset (Vertex w), A ⊆ side w true ∧ A.card = k ∧ T = side w false ∪ A ∧
      T.card = Fintype.card (Vertex w) / 2 + k ∧ Cover w T A ∧
      (∀ C, Cover w T C → k ≤ C.card) ∧
      (∃ M : Finset (Vertex w × Vertex w), M.card = k ∧ Matching M ∧
        ∀ e ∈ M, Component.retained w T e.1 e.2) ∧
      ∀ M : Finset (Vertex w × Vertex w), Matching M →
        (∀ e ∈ M, Component.retained w T e.1 e.2) → M.card ≤ k := by
  obtain ⟨A, T, ha, ca, ht, ct, upper⟩ := sharpness_upper h k hk
  have inside : ∀ x y, Component.retained w T x y → InternalPos T (x, y) :=
    fun _ _ e => ⟨e.1, e.2.1, e.2.2.1⟩
  have cover : Cover w T A := by
    intro x y e
    have hi := inside x y e
    rw [ht] at hi
    have ho := oddEnd_mem hi
    unfold oddEnd at ho
    split at ho
    · exact Or.inl ho
    · exact Or.inr ho
  obtain ⟨M, lo, hm, he⟩ := matching_of_cover_bound (bound T ct)
  have hi := (matching_le_cover hm he cover).trans_eq ca
  refine ⟨A, T, ha, ca, ht, ct, cover, bound T ct, ⟨M, le_antisymm hi lo, hm, he⟩, ?_⟩
  intro N hn en
  exact upper N hn fun e g => inside _ _ (en e g)

end Integrated

#check Integrated.Cover
#print axioms Integrated.Cover
#check Integrated.retained_symm
#print axioms Integrated.retained_symm
#check Integrated.matching_of_cover_bound
#print axioms Integrated.matching_of_cover_bound
#check Integrated.matching_le_cover
#print axioms Integrated.matching_le_cover
#check Integrated.matching_iff_cover_bound
#print axioms Integrated.matching_iff_cover_bound
#check Integrated.exact_sharpness_of_cover_bound
#print axioms Integrated.exact_sharpness_of_cover_bound
