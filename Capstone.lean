import Integration
import Profile

open Neighbor CubeParity
namespace Capstone

/-- The sole outstanding input. -/
def Bound : Prop := ∀ w : List Rat, (∀ a ∈ w, 0 ≤ a) →
  0 < Neighbor.energy w → Profile.LocalBound w

variable {w : List Rat}

/-- Attainable retained matching cardinalities for a fixed placement. -/
def sizes (w : List Rat) (S : Finset (Vertex w)) : Set ℕ :=
  {n | ∃ M : Finset (Vertex w × Vertex w), M.card = n ∧ Matching M ∧
    ∀ e ∈ M, Component.retained w S e.1 e.2}

private theorem half {n : ℕ} (h : 0 < n) : 2 ^ n / 2 = (2 : ℕ) ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ n => simp [pow_succ]

private theorem full_half (he : 0 < energy w) :
    2 ^ w.length / 2 = (2 : ℕ) ^ (w.length - 1) := by
  apply half
  cases w with
  | nil => simp [energy] at he
  | cons => simp

/-- An exact k-edge submatching, with degrees measured in the original S. -/
theorem matching (b : Bound) (hw : ∀ a ∈ w, 0 ≤ a) (he : 0 < energy w)
    (S : Finset (Vertex w)) (k : ℕ) (hk : 2 ^ (w.length - 1) + k ≤ S.card) :
    ∃ M : Finset (Vertex w × Vertex w), M.card = k ∧ Matching M ∧
      ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∈ S ∧
        (∃ i, 0 < weightAt i w ∧ flipAt i w e.1 = e.2) ∧
        energy w ≤ degT S e.1 * degT S e.2 := by
  have lower : ∀ C, Integrated.Cover w S C → k ≤ C.card := by
    intro C hc
    have h := b w hw he S C hc
    rw [full_half he] at h
    omega
  obtain ⟨M, hm, dis, edges⟩ := Integrated.matching_iff_cover_bound.mpr lower
  obtain ⟨N, sub, card⟩ := Finset.exists_subset_card_eq hm
  exact ⟨N, card, fun e h f g => dis e (sub h) f (sub g), fun e h => edges e (sub h)⟩

/-- Equality includes both endpoints k = 0 and k = half. -/
theorem sharpness (b : Bound) (hw : ∀ a ∈ w, 0 ≤ a) (he : 0 < energy w)
    (k : ℕ) (hk : k ≤ 2 ^ (w.length - 1)) :
    ∃ A S : Finset (Vertex w), A ⊆ side w true ∧ A.card = k ∧ S = side w false ∪ A ∧
      S.card = 2 ^ (w.length - 1) + k ∧ IsGreatest (sizes w S) k := by
  have eq : Fintype.card (Vertex w) / 2 = 2 ^ (w.length - 1) := by
    rw [card_vertex, full_half he]
  have lower : ∀ T : Finset (Vertex w), T.card = Fintype.card (Vertex w) / 2 + k →
      ∀ C, Integrated.Cover w T C → k ≤ C.card := by
    intro T ht C hc
    have h := b w hw he T C hc
    rw [card_vertex] at ht
    omega
  obtain ⟨A, S, sub, ca, hs, cs, _, _, witness, upper⟩ :=
    Integrated.exact_sharpness_of_cover_bound he k (eq ▸ hk : k ≤ Fintype.card (Vertex w) / 2) lower
  rw [eq] at cs
  refine ⟨A, S, sub, ca, hs, cs, witness, ?_⟩
  rintro _ ⟨M, rfl, hm, hm'⟩
  exact upper M hm hm'

/-- The outer minimum ranges over placements; each inner maximum is attained. -/
theorem profile_minimum (b : Bound) (hw : ∀ a ∈ w, 0 ≤ a) (he : 0 < energy w)
    (s : Vertex (Component.zeros w) → ℕ) (hs : ∀ c, s c ≤ 2 ^ (Component.positives w).length) :
    IsLeast {n : ℕ | ∃ S : Finset (Vertex w),
      Profile.HasProfile (Component.layout w hw) S s ∧ IsGreatest (sizes w S) n}
      (∑ c, (s c - 2 ^ ((Component.positives w).length - 1))) := by
  let t := Component.layout w hw
  have localBound := b _ (fun a ha => (Component.all_pos t a ha).le)
    (show 0 < energy (Component.positives w) by rw [← Component.energy_eq t]; exact he)
  have lower : ∀ T : Finset (Vertex w), Profile.HasProfile t T s →
      ∃ M : Finset (Vertex w × Vertex w), Profile.excess (Component.positives w) s ≤ M.card ∧
        Matching M ∧ ∀ e ∈ M, Component.retained w T e.1 e.2 := by
    intro T ht
    exact Integrated.matching_iff_cover_bound.mpr fun _ hc => Profile.cover_lower t localBound ht hc
  rw [← half (Component.dimension_pos t he)]
  obtain ⟨S, C, hS, _, hc, cc⟩ := Profile.attain t he s hs
  obtain ⟨M, lo, hm, em⟩ := lower S hS
  have hi := (Integrated.matching_le_cover hm em hc).trans_eq cc
  refine ⟨⟨S, hS, ⟨M, le_antisymm hi lo, hm, em⟩, ?_⟩, ?_⟩
  · rintro _ ⟨N, rfl, hn, en⟩
    exact (Integrated.matching_le_cover hn en hc).trans_eq cc
  · rintro n ⟨T, ht, hmax⟩
    obtain ⟨N, le, hn, en⟩ := lower T ht
    exact le.trans (hmax.2 (show N.card ∈ sizes w T from ⟨N, rfl, hn, en⟩))

end Capstone
