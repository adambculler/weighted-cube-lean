import Capstone
import Cover
open Neighbor CubeParity Finset
namespace FinalCube

theorem bound_of_cover : Capstone.Bound := by
  intro w hw he U D hcov
  have hh : 2 ^ w.length / 2 = (2 : ℕ) ^ (w.length - 1) := by
    cases w with
    | nil => simp [energy] at he
    | cons => simp [pow_succ]
  rw [hh]
  by_contra h
  have hd : (D ∩ U).card ≤ D.card := card_le_card inter_subset_left
  have ht : (U \ D).card > 2 ^ (w.length - 1) := by
    rw [card_sdiff]
    omega
  obtain ⟨x, i, hx, hy, hi, hp⟩ := Cover.exists_retained_edge_of_card_gt hw he
    (show U \ D ⊆ U from fun _ hv => (mem_sdiff.mp hv).1) ht
  obtain ⟨hxU,hxD⟩ := mem_sdiff.mp hx
  obtain ⟨hyU,hyD⟩ := mem_sdiff.mp hy
  exact (hcov x (flipAt i w x) ⟨hxU,hyU,⟨i,hi,rfl⟩,hp⟩).elim hxD hyD

variable {w : List Rat}
theorem matching (hw : ∀ a ∈ w, 0 ≤ a) (he : 0 < energy w)
    (S : Finset (Vertex w)) (k : ℕ) (hk : 2 ^ (w.length - 1) + k ≤ S.card) :
    ∃ M : Finset (Vertex w × Vertex w), M.card = k ∧ Matching M ∧
      ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∈ S ∧
        (∃ i, 0 < weightAt i w ∧ flipAt i w e.1 = e.2) ∧
        energy w ≤ degT S e.1 * degT S e.2 :=
  Capstone.matching bound_of_cover hw he S k hk

theorem sharpness (hw : ∀ a ∈ w, 0 ≤ a) (he : 0 < energy w)
    (k : ℕ) (hk : k ≤ 2 ^ (w.length - 1)) :
    ∃ A S : Finset (Vertex w), A ⊆ side w true ∧ A.card = k ∧ S = side w false ∪ A ∧
      S.card = 2 ^ (w.length - 1) + k ∧ IsGreatest (Capstone.sizes w S) k :=
  Capstone.sharpness bound_of_cover hw he k hk

theorem profile_minimum (hw : ∀ a ∈ w, 0 ≤ a) (he : 0 < energy w)
    (s : Vertex (Component.zeros w) → ℕ) (hs : ∀ c, s c ≤ 2 ^ (Component.positives w).length) :
    IsLeast {n : ℕ | ∃ S : Finset (Vertex w),
      Profile.HasProfile (Component.layout w hw) S s ∧ IsGreatest (Capstone.sizes w S) n}
      (∑ c, (s c - 2 ^ ((Component.positives w).length - 1))) :=
  Capstone.profile_minimum bound_of_cover hw he s hs
end FinalCube
#check @FinalCube.bound_of_cover
#check @FinalCube.matching
#check @FinalCube.sharpness
#check @FinalCube.profile_minimum
#print axioms FinalCube.bound_of_cover
#print axioms FinalCube.matching
#print axioms FinalCube.sharpness
#print axioms FinalCube.profile_minimum
