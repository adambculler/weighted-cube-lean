import Neighbor

/-! Decompose nonnegative rational cubes in coordinate order. A layout records
which bits are frozen. Its indices avoid casts in the flip and degree recursions. -/
noncomputable section
open Neighbor
namespace Component

abbrev zeros (w : List Rat) := w.filter (fun a => decide (a = 0))
abbrev positives (w : List Rat) := w.filter (fun a => decide (0 < a))

inductive Layout : List Rat → List Rat → List Rat → Type where
  | nil : Layout [] [] []
  | freeze {w z p} : Layout w z p → Layout (0 :: w) (0 :: z) p
  | live {w z p} {a : Rat} : 0 < a → Layout w z p → Layout (a :: w) z (a :: p)

def layout (w : List Rat) (hw : ∀ a ∈ w, 0 ≤ a) : Layout w (zeros w) (positives w) := by
  induction w with
  | nil => exact .nil
  | cons a w ih =>
    have t := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    by_cases e : a = 0
    · subst a
      simpa [zeros, positives] using Layout.freeze t
    · have h := lt_of_le_of_ne (hw a (by simp)) (Ne.symm e)
      simpa [zeros, positives, h, e] using Layout.live h t

variable {w z p : List Rat}

def coords {w z p : List Rat} : Layout w z p → Vertex w ≃ Vertex z × Vertex p
  | .nil => ⟨fun _ => ((), ()), fun _ => (), by intro x; rfl, by intro x; rfl⟩
  | .freeze t =>
    let e := coords t
    { toFun := fun x => ((x.1, (e x.2).1), (e x.2).2)
      invFun := fun y => (y.1.1, e.symm (y.1.2, y.2))
      left_inv := by intro x; simp
      right_inv := by intro y; simp }
  | .live _ t =>
    let e := coords t
    { toFun := fun x => ((e x.2).1, x.1, (e x.2).2)
      invFun := fun y => (y.2.1, e.symm (y.1, y.2.2))
      left_inv := by intro x; simp
      right_inv := by intro y; simp }

def decompose (w : List Rat) (hw : ∀ a ∈ w, 0 ≤ a) :
    Vertex w ≃ Vertex (zeros w) × Vertex (positives w) := coords (layout w hw)

theorem energy_eq (t : Layout w z p) : energy w = energy p := by
  induction t with
  | nil => rfl
  | freeze _ ih | live _ _ ih => simp [energy, ih]

theorem all_pos (t : Layout w z p) : ∀ a ∈ p, 0 < a := by
  induction t with
  | nil => simp
  | freeze _ ih => exact ih
  | live h _ ih => exact List.forall_mem_cons.mpr ⟨h, ih⟩

theorem dimension_pos (t : Layout w z p) (h : 0 < energy w) : 0 < p.length := by
  rw [energy_eq t] at h
  cases p with
  | nil => simp [energy] at h
  | cons => simp

/-- Embed a reduced vertex without disturbing any frozen bit. -/
def embed (t : Layout w z p) (c : Vertex z) (x : Vertex p) : Vertex w :=
  (coords t).symm (c, x)

@[simp] theorem coords_embed (t : Layout w z p) (c : Vertex z) (x : Vertex p) :
    coords t (embed t c x) = (c, x) := (coords t).apply_symm_apply _

@[simp] theorem embed_coords (t : Layout w z p) (v : Vertex w) :
    embed t (coords t v).1 (coords t v).2 = v := (coords t).symm_apply_apply _

theorem restrict_flip (t : Layout w z p) (i : Nat) (hi : 0 < weightAt i w) :
    ∃ j, weightAt j p = weightAt i w ∧ ∀ c x,
      flipAt i w (embed t c x) = embed t c (flipAt j p x) := by
  induction t generalizing i with
  | nil => simp [weightAt] at hi
  | freeze t ih =>
    cases i with
    | zero => simp [weightAt] at hi
    | succ i =>
      obtain ⟨j,hj,h⟩ := ih i hi
      exact ⟨j,hj,fun c x => congrArg (Prod.mk c.1) (h c.2 x)⟩
  | live _ t ih =>
    cases i with
    | zero => exact ⟨0,rfl,fun _ _ => rfl⟩
    | succ i =>
      obtain ⟨j,hj,h⟩ := ih i hi
      exact ⟨j+1,hj,fun c x => congrArg (Prod.mk x.1) (h c x.2)⟩

theorem lift_flip (t : Layout w z p) (j : Nat) (hj : 0 < weightAt j p) :
    ∃ i, weightAt i w = weightAt j p ∧ ∀ c x,
      flipAt i w (embed t c x) = embed t c (flipAt j p x) := by
  induction t generalizing j with
  | nil => simp [weightAt] at hj
  | freeze t ih =>
    obtain ⟨i,hi,h⟩ := ih j hj
    exact ⟨i+1,hi,fun c x => congrArg (Prod.mk c.1) (h c.2 x)⟩
  | live _ t ih =>
    cases j with
    | zero => exact ⟨0,rfl,fun _ _ => rfl⟩
    | succ j =>
      obtain ⟨i,hi,h⟩ := ih j hj
      exact ⟨i+1,hi,fun c x => congrArg (Prod.mk x.1) (h c x.2)⟩

theorem fixed_component (t : Layout w z p) (i : Nat) (hi : 0 < weightAt i w) (v : Vertex w) :
    (coords t (flipAt i w v)).1 = (coords t v).1 := by
  obtain ⟨_,_,h⟩ := restrict_flip t i hi
  have e := h (coords t v).1 (coords t v).2
  rw [embed_coords] at e
  rw [e, coords_embed]

#print axioms coords_embed
#print axioms embed_coords

/-- Pull back the original set along one embedding; never project the whole set. -/
def fiber (t : Layout w z p) (S : Finset (Vertex w)) (c : Vertex z) : Finset (Vertex p) :=
  Finset.univ.filter fun x => embed t c x ∈ S

theorem mem_fiber (t : Layout w z p) (S : Finset (Vertex w)) (c : Vertex z) (x : Vertex p) :
    x ∈ fiber t S c ↔ embed t c x ∈ S := by simp [fiber]

private theorem peel {a : Rat} {u : List Rat} (S : Finset (Vertex (a :: u)))
    (b : Bool) (x : Vertex u) :
    degT S (b,x) = (if (!b,x) ∈ S then a else 0) + degT (sliceFinset b S) x :=
  degT_cons (a := a) (w := u) (T := S) (b := b) (z := x)

theorem degree_of_mem (t : Layout w z p) (S : Finset (Vertex w)) (c : Vertex z)
    (U : Finset (Vertex p)) (h : ∀ x, x ∈ U ↔ embed t c x ∈ S) (x : Vertex p) :
    degT S (embed t c x) = degT U x := by
  induction t with
  | nil => simp [degT]
  | @freeze w z p t ih =>
    change degT S (c.1, embed t c.2 x) = _
    rw [peel (a := 0) (u := w), ite_self, zero_add]
    exact ih (sliceFinset c.1 S) c.2 U (fun y => (h y).trans mem_sliceFinset.symm) x
  | @live w z p a _ t ih =>
    change degT S (x.1, embed t c x.2) = degT U (x.1, x.2)
    rw [peel (a := a) (u := w), peel (a := a) (u := p)]
    congr 1
    · exact if_congr (h (!x.1,x.2)).symm rfl rfl
    · apply ih (sliceFinset x.1 S) c (sliceFinset x.1 U) _ x.2
      intro y
      exact mem_sliceFinset.trans ((h (x.1,y)).trans mem_sliceFinset.symm)

theorem degree_eq (t : Layout w z p) (S : Finset (Vertex w)) (c : Vertex z) (x : Vertex p) :
    degT S (embed t c x) = degT (fiber t S c) x :=
  degree_of_mem t S c _ (mem_fiber t S c) x

/-- The coordinate edge predicate with no threshold or membership test yet. -/
def positiveEdge (w : List Rat) (v u : Vertex w) : Prop :=
  ∃ i, 0 < weightAt i w ∧ flipAt i w v = u

/-- Both degrees are taken in S before testing the threshold. -/
def retained (w : List Rat) (S : Finset (Vertex w)) (v u : Vertex w) : Prop :=
  v ∈ S ∧ u ∈ S ∧ positiveEdge w v u ∧ energy w ≤ degT S v * degT S u

theorem positiveEdge_iff (t : Layout w z p) (c d : Vertex z) (x y : Vertex p) :
    positiveEdge w (embed t c x) (embed t d y) ↔ c = d ∧ positiveEdge p x y := by
  constructor
  · rintro ⟨i,hi,e⟩
    obtain ⟨j,hj,h⟩ := restrict_flip t i hi
    rw [h] at e
    have k := (coords t).symm.injective e
    exact ⟨congrArg Prod.fst k, j, hj.symm ▸ hi, congrArg Prod.snd k⟩
  · rintro ⟨rfl,j,hj,rfl⟩
    obtain ⟨i,hi,h⟩ := lift_flip t j hj
    exact ⟨i,hi.symm ▸ hj,h c x⟩

theorem retained_iff (t : Layout w z p) (S : Finset (Vertex w))
    (c d : Vertex z) (x y : Vertex p) :
    retained w S (embed t c x) (embed t d y) ↔ c = d ∧ retained p (fiber t S c) x y := by
  unfold retained
  rw [positiveEdge_iff, energy_eq t, degree_eq, degree_eq, mem_fiber, mem_fiber]
  by_cases e : c = d
  · subst d; simp
  · simp [e]

/-- Direct interface using the two list filters, without an abstract layout premise. -/
theorem reduce_retained (hw : ∀ a ∈ w, 0 ≤ a) (S : Finset (Vertex w)) (v u : Vertex w) :
    retained w S v u ↔ (decompose w hw v).1 = (decompose w hw u).1 ∧
      retained (positives w) (fiber (layout w hw) S (decompose w hw v).1)
        (decompose w hw v).2 (decompose w hw u).2 := by
  simpa only [decompose, embed_coords] using retained_iff (layout w hw) S
    (coords (layout w hw) v).1 (coords (layout w hw) u).1
    (coords (layout w hw) v).2 (coords (layout w hw) u).2

/-- Make one full set from independently chosen local sets. -/
def assemble (t : Layout w z p) (U : Vertex z → Finset (Vertex p)) : Finset (Vertex w) :=
  Finset.univ.filter fun v => (coords t v).2 ∈ U (coords t v).1

theorem fiber_assemble (t : Layout w z p) (U : Vertex z → Finset (Vertex p)) (c : Vertex z) :
    fiber t (assemble t U) c = U c := by
  ext x
  rw [mem_fiber]
  simp [assemble]

theorem assemble_fiber (t : Layout w z p) (S : Finset (Vertex w)) :
    assemble t (fiber t S) = S := by
  ext v
  simp [assemble, mem_fiber]

def setEquiv (t : Layout w z p) : Finset (Vertex w) ≃ (Vertex z → Finset (Vertex p)) where
  toFun := fiber t
  invFun := assemble t
  left_inv := assemble_fiber t
  right_inv := fun U => funext (fiber_assemble t U)

theorem card_fiber (t : Layout w z p) (S : Finset (Vertex w)) (c : Vertex z) :
    (fiber t S c).card = (S.filter fun v => (coords t v).1 = c).card := by
  refine Finset.card_bij (fun x _ => embed t c x) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨(mem_fiber t S c x).mp hx, by simp⟩
  · intro x _ y _ h
    exact congrArg Prod.snd ((coords t).symm.injective h)
  · intro v hv
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hv
    subst c
    exact ⟨(coords t v).2, (mem_fiber _ _ _ _).mpr (by simpa using h), embed_coords t v⟩

theorem sum_card_fiber (t : Layout w z p) (S : Finset (Vertex w)) :
    (∑ c : Vertex z, (fiber t S c).card) = S.card := by
  simp_rw [card_fiber]
  exact Finset.card_eq_sum_card_fiberwise (f := fun v => (coords t v).1)
    (t := Finset.univ) (s := S) (fun _ _ => Finset.mem_univ _ ) |>.symm

theorem realize_counts (t : Layout w z p) (s : Vertex z → ℕ) (hs : ∀ c, s c ≤ 2 ^ p.length) :
    ∃ S : Finset (Vertex w), ∀ c, (fiber t S c).card = s c := by
  have ex : ∀ c, ∃ U : Finset (Vertex p), U.card = s c := by
    intro c
    obtain ⟨U,_,h⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Vertex p)))
      (show s c ≤ _ by rw [Finset.card_univ, card_vertex]; exact hs c)
    exact ⟨U,h⟩
  choose U h using ex
  exact ⟨assemble t U, fun c => by rw [fiber_assemble, h]⟩

/-- Every pair in the full positive cube is joined by positive flips. -/
theorem positive_connected (hp : ∀ a ∈ p, 0 < a) (x y : Vertex p) :
    Relation.ReflTransGen (positiveEdge p) x y := by
  induction p with
  | nil => exact .refl
  | cons a p ih =>
    have ha := hp a (by simp)
    have tail := ih (fun b hb => hp b (List.mem_cons_of_mem _ hb)) x.2 y.2
    have walk : Relation.ReflTransGen (positiveEdge (a :: p)) x (x.1, y.2) := by
      refine Relation.ReflTransGen.lift (r := positiveEdge p) (Prod.mk x.1) ?_ _ _ tail
      rintro u v ⟨i,hi,rfl⟩
      exact ⟨i+1,hi,rfl⟩
    by_cases h : x.1 = y.1
    · rwa [h, Prod.mk.eta] at walk
    · have e : (!x.1) = y.1 := by revert h; cases x.1 <;> cases y.1 <;> simp
      exact walk.tail ⟨0, ha, by change (!x.1, y.2) = y; rw [e]⟩

/-- Components here are those of the full positive-edge graph, not of S. -/
theorem reachable_iff (t : Layout w z p) (v u : Vertex w) :
    Relation.ReflTransGen (positiveEdge w) v u ↔ (coords t v).1 = (coords t u).1 := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨i,hi,rfl⟩ := step
      exact ih.trans (fixed_component t i hi _).symm
  · intro h
    have walk := positive_connected (all_pos t) (coords t v).2 (coords t u).2
    have lift : Relation.ReflTransGen (positiveEdge w)
        (embed t (coords t v).1 (coords t v).2) (embed t (coords t v).1 (coords t u).2) := by
      exact Relation.ReflTransGen.lift (r := positiveEdge p) (embed t (coords t v).1)
        (fun x y e => (positiveEdge_iff t _ _ x y).mpr ⟨rfl,e⟩) _ _ walk
    rwa [embed_coords, h, embed_coords] at lift

end Component

#print axioms Component.zeros
#print axioms Component.positives
#print axioms Component.layout
#print axioms Component.coords
#print axioms Component.decompose
#print axioms Component.energy_eq
#print axioms Component.all_pos
#print axioms Component.dimension_pos
#print axioms Component.embed
#print axioms Component.restrict_flip
#print axioms Component.lift_flip
#print axioms Component.fixed_component
#print axioms Component.fiber
#print axioms Component.mem_fiber
#print axioms Component.degree_of_mem
#print axioms Component.degree_eq
#print axioms Component.positiveEdge
#print axioms Component.retained
#print axioms Component.positiveEdge_iff
#print axioms Component.retained_iff
#print axioms Component.reduce_retained
#print axioms Component.assemble
#print axioms Component.fiber_assemble
#print axioms Component.assemble_fiber
#print axioms Component.setEquiv
#print axioms Component.card_fiber
#print axioms Component.sum_card_fiber
#print axioms Component.realize_counts
#print axioms Component.positive_connected
#print axioms Component.reachable_iff
