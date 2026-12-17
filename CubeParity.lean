import Neighbor

open Neighbor Finset
noncomputable section
namespace CubeParity

def parity : (w : List Rat) → Vertex w → Bool
  | [], _ => false
  | _ :: w, p => if p.1 then !(parity w p.2) else parity w p.2

theorem parity_flipAt {w : List Rat} {i : Nat} (hi : i < w.length) (x : Vertex w) :
    parity w (flipAt i w x) = !(parity w x) := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a w ih =>
    change Bool × Vertex w at x
    obtain ⟨b, y⟩ := x
    cases i with
    | zero => cases b <;> simp [parity, flipAt]
    | succ i =>
      have h : i < w.length := Nat.lt_of_succ_lt_succ hi
      cases b <;> simp [parity, flipAt, ih h]

theorem parity_flip_pos {w : List Rat} {i : Nat} (hi : 0 < weightAt i w) (x : Vertex w) :
    parity w (flipAt i w x) = !(parity w x) := by
  apply parity_flipAt
  clear x
  induction w generalizing i with
  | nil => simp [weightAt] at hi
  | cons a w ih =>
    cases i with
    | zero => simp
    | succ i => exact Nat.succ_lt_succ (ih hi)

def side (w : List Rat) (b : Bool) : Finset (Vertex w) :=
  univ.filter fun x => parity w x = b

@[simp] theorem mem_side {w : List Rat} {b : Bool} {x : Vertex w} :
    x ∈ side w b ↔ parity w x = b := by simp [side]

theorem balanced {w : List Rat} (h : 0 < energy w) :
    (side w false).card = (side w true).card := by
  have hn : 0 < w.length := by cases w <;> simp_all [energy]
  have inv : Function.Involutive (flipAt 0 w) := by
    intro x
    cases w with
    | nil => simp at hn
    | cons a w =>
      change Bool × Vertex w at x
      simp [flipAt]
  refine card_bij' (fun x _ => flipAt 0 w x) (fun x _ => flipAt 0 w x)
    ?_ ?_ (fun x _ => inv x) (fun x _ => inv x)
  · intro x hx
    simp [parity_flipAt hn, mem_side.mp hx]
  · intro x hx
    simp [parity_flipAt hn, mem_side.mp hx]

theorem card_side {w : List Rat} (h : 0 < energy w) (b : Bool) :
    (side w b).card = Fintype.card (Vertex w) / 2 := by
  have total : (side w true).card + (side w false).card = Fintype.card (Vertex w) := by
    simpa [side] using card_filter_add_card_filter_not (s := univ) (fun x => parity w x = true)
  have eq := balanced h
  cases b <;> omega

end CubeParity
end
#check CubeParity.parity
#print axioms CubeParity.parity
#check CubeParity.parity_flipAt
#print axioms CubeParity.parity_flipAt
#check CubeParity.parity_flip_pos
#print axioms CubeParity.parity_flip_pos
#check CubeParity.side
#print axioms CubeParity.side
#check CubeParity.mem_side
#print axioms CubeParity.mem_side
#check CubeParity.balanced
#print axioms CubeParity.balanced
#check CubeParity.card_side
#print axioms CubeParity.card_side
