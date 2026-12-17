import CubeParity

open Neighbor Finset
noncomputable section
namespace CubeParity
variable {w : List Rat}

theorem select_odd (h : 0 < energy w) (k : Nat) (hk : k ≤ Fintype.card (Vertex w) / 2) :
    ∃ S : Finset (Vertex w), S ⊆ side w true ∧ S.card = k := by
  have hp : 0 < (powersetCard k (side w true)).card := by
    rw [card_powersetCard, card_side h]
    exact Nat.choose_pos hk
  obtain ⟨S, hs⟩ := card_pos.mp hp
  exact ⟨S, mem_powersetCard.mp hs⟩

theorem card_selection (h : 0 < energy w) {S : Finset (Vertex w)} (hs : S ⊆ side w true) :
    (side w false ∪ S).card = Fintype.card (Vertex w) / 2 + S.card := by
  have hd : Disjoint (side w false) S := by
    refine disjoint_left.mpr fun x he ho => ?_
    exact Bool.false_ne_true ((mem_side.mp he).symm.trans (mem_side.mp (hs ho)))
  rw [card_union_of_disjoint hd, card_side h]

/-- Projection to the odd endpoint, independent of the order of the two vertices. -/
def oddEnd (e : Vertex w × Vertex w) : Vertex w :=
  if parity w e.1 then e.1 else e.2

/-- No two distinct pairs share any vertex, including in opposite positions. -/
def Matching (M : Finset (Vertex w × Vertex w)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f

def InternalPos (T : Finset (Vertex w)) (e : Vertex w × Vertex w) : Prop :=
  e.1 ∈ T ∧ e.2 ∈ T ∧ ∃ i, 0 < weightAt i w ∧ flipAt i w e.1 = e.2

theorem oddEnd_inj {M : Finset (Vertex w × Vertex w)} (hm : Matching M) :
    Set.InjOn oddEnd (↑M : Set (Vertex w × Vertex w)) := by
  intro e he f hf hef
  apply hm e he f hf
  unfold oddEnd at hef
  split_ifs at hef <;> tauto

theorem oddEnd_mem {S : Finset (Vertex w)} {e : Vertex w × Vertex w}
    (he : InternalPos (side w false ∪ S) e) : oddEnd e ∈ S := by
  obtain ⟨hx, hy, i, hi, hxy⟩ := he
  have hp := parity_flip_pos hi e.1
  rw [hxy] at hp
  have pick : ∀ x ∈ side w false ∪ S, parity w x = true → x ∈ S := by
    intro x hx ho
    exact (mem_union.mp hx).resolve_left (by simp [ho])
  unfold oddEnd
  cases h : parity w e.1 with
  | false => exact pick _ hy (by simp [hp, h])
  | true => exact pick _ hx h

theorem matching_le {S : Finset (Vertex w)} {M : Finset (Vertex w × Vertex w)}
    (hm : Matching M) (he : ∀ e ∈ M, InternalPos (side w false ∪ S) e) :
    M.card ≤ S.card :=
  card_le_card_of_injOn oddEnd (fun e h => oddEnd_mem (he e h)) (oddEnd_inj hm)

/-- A single selection works against every matching, hence also any further edge restriction. -/
theorem sharpness_upper (h : 0 < energy w) (k : Nat) (hk : k ≤ Fintype.card (Vertex w) / 2) :
    ∃ S T : Finset (Vertex w), S ⊆ side w true ∧ S.card = k ∧ T = side w false ∪ S ∧
      T.card = Fintype.card (Vertex w) / 2 + k ∧
      ∀ M : Finset (Vertex w × Vertex w), Matching M → (∀ e ∈ M, InternalPos T e) → M.card ≤ k := by
  obtain ⟨S, hs, hc⟩ := select_odd h k hk
  refine ⟨S, side w false ∪ S, hs, hc, rfl, ?_, ?_⟩
  · rw [card_selection h hs, hc]
  · intro M hm he
    exact (matching_le hm he).trans_eq hc

end CubeParity
end
#check CubeParity.select_odd
#print axioms CubeParity.select_odd
#check CubeParity.card_selection
#print axioms CubeParity.card_selection
#check CubeParity.oddEnd
#print axioms CubeParity.oddEnd
#check CubeParity.Matching
#print axioms CubeParity.Matching
#check CubeParity.InternalPos
#print axioms CubeParity.InternalPos
#check CubeParity.oddEnd_inj
#print axioms CubeParity.oddEnd_inj
#check CubeParity.oddEnd_mem
#print axioms CubeParity.oddEnd_mem
#check CubeParity.matching_le
#print axioms CubeParity.matching_le
#check CubeParity.sharpness_upper
#print axioms CubeParity.sharpness_upper
