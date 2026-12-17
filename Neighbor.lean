import Mathlib

/-! Signed neighbor sums for globally bounded supported signals. -/
noncomputable section

set_option warn.classDefReducibility false

open List Finset

namespace Neighbor

/-! ## §CubeOperator — adapted from Cube.lean (namespace Cube → Neighbor),
except for one added `@[reducible]` attribute on `Vertex` (elaboration aid only: it lets
unification see through `Vertex (a :: w) ≡ Bool × Vertex w`; the semantics are unchanged).
One Boolean coordinate per weight; zero dimensions have a single vertex. -/

@[reducible] def Vertex : List Rat → Type
  | [] => Unit
  | _ :: w => Bool × Vertex w

abbrev Signal (w : List Rat) := Vertex w → Rat

def energy : List Rat → Rat
  | [] => 0
  | a :: w => a*a + energy w

/-- Opposite signs on the two copies; each cross-edge has weight a. -/
def D : (w : List Rat) → Signal w → Signal w
  | [], _ => fun _ => 0
  | a :: w, f => fun p =>
      if p.1 then a*f (false,p.2) - D w (fun z => f (true,z)) p.2
      else D w (fun z => f (false,z)) p.2 + a*f (true,p.2)

theorem linear (w : List Rat) (f g : Signal w) (s t : Rat) (x : Vertex w) :
    D w (fun y => s*f y + t*g y) x = s*D w f x + t*D w g x := by
  induction w with
  | nil => simp [D]
  | cons a w ih =>
    change Bool × Vertex w at x
    rcases x with ⟨b,x⟩
    cases b <;> simp only [D, Bool.false_eq_true, ↓reduceIte] <;> rw [ih] <;> grind

theorem square (w : List Rat) (f : Signal w) (x : Vertex w) :
    D w (D w f) x = energy w * f x := by
  induction w with
  | nil => simp [D,energy]
  | cons a w ih =>
    change Bool × Vertex w at x
    let l : Signal w := fun y => f (false,y)
    let r : Signal w := fun y => f (true,y)
    have lo : (fun y : Vertex w => D (a::w) f (false,y)) =
        (fun y => 1 * D w l y + a * r y) := by
      funext y; simp [D,l,r]
    have hi : (fun y : Vertex w => D (a::w) f (true,y)) =
        (fun y => a * l y + (-1) * D w r y) := by
      funext y; simp [D,l,r]; grind
    rcases x with ⟨b,x⟩
    cases b
    · change D w (fun y => D (a::w) f (false,y)) x + a * (a*l x - D w r x) = (a*a+energy w)*l x
      rw [lo, linear, ih]; grind
    · change a * (D w l x + a*r x) - D w (fun y => D (a::w) f (true,y)) x = (a*a+energy w)*r x
      rw [hi, linear, ih]; grind

/-! Sanity guards pinning down `D`'s exact action on small dimensions. Hand-derived
table for n=2, weights [a,b] (vertex b₀b₁): Df(00)=b·f(01)+a·f(10); Df(01)=b·f(00)+a·f(11);
Df(10)=a·f(00)−b·f(11); Df(11)=a·f(01)−b·f(10). The examples below match it. -/

example (g : Signal []) (x : Vertex []) : D [] g x = 0 := rfl

example (f : Signal [(1:Rat)]) :
    D [1] f (false, ()) = f (true, ()) ∧ D [1] f (true, ()) = f (false, ()) := by
  constructor <;> simp [D]

example (f : Signal [(1:Rat), 2]) :
    D [1,2] f (true,(false,())) = f (false,(false,())) - 2 * f (true,(true,())) ∧
    D [1,2] f (false,(true,())) = 2 * f (false,(false,())) + 1 * f (true,(true,())) := by
  constructor <;> simp [D]

theorem energy_cons' (a : Rat) (w : List Rat) : energy (a :: w) = a*a + energy w := rfl

/-! ## §VertexInfra — finite/decidable structure of the recursive vertex type. -/

/-- Canonical inhabitant (used only for instances). -/
def vertexInhab : (w : List Rat) → Vertex w
  | [] => ()
  | _ :: w => (false, vertexInhab w)

instance vertexNonempty (w : List Rat) : Nonempty (Vertex w) := ⟨vertexInhab w⟩

instance vertexDecidableEq (w : List Rat) : DecidableEq (Vertex w) := Classical.decEq _

def vertexFintypeAux : (w : List Rat) → Fintype (Vertex w)
  | [] => inferInstance
  | _a :: w =>
      haveI : Fintype (Vertex w) := vertexFintypeAux w
      inferInstance

instance instFintypeVertex (w : List Rat) : Fintype (Vertex w) := vertexFintypeAux w

theorem card_vertex (w : List Rat) : Fintype.card (Vertex w) = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have e : Vertex (a :: w) ≃ Bool × Vertex w := Equiv.refl _
    calc Fintype.card (Vertex (a :: w))
        = Fintype.card (Bool × Vertex w) := Fintype.card_congr e
      _ = Fintype.card Bool * Fintype.card (Vertex w) := Fintype.card_prod Bool (Vertex w)
      _ = 2 * Fintype.card (Vertex w) := by rw [Fintype.card_bool]
      _ = 2 * 2 ^ w.length := by rw [ih]
      _ = 2 ^ (a :: w).length := by rw [List.length_cons, pow_succ]; ring

/-! ## §DegreeAPI — coordinate flips and weighted degree inside a set. -/

/-- Flip coordinate `i` of vertex `x` (weights `w`). Unreachable garbage (`x`) for
`i ≥ w.length`; all uses here index below the length. -/
def flipAt : (i : Nat) → (w : List Rat) → Vertex w → Vertex w
  | 0, _ :: _w, p => (!p.1, p.2)
  | i + 1, _ :: w, p => (p.1, flipAt i w p.2)
  | _, [], _ => ()

/-- Weight of coordinate `i` (weights `w`); `0` for out-of-range indices. -/
def weightAt : Nat → List Rat → Rat
  | 0, a :: _ => a
  | i + 1, _ :: w => weightAt i w
  | _, [] => 0

/-- Weighted degree of `x` inside `T`: sum of weights `wᵢ` over coordinates whose flip
of `x` stays in `T`. For `T = univ` this is the full weighted degree. -/
def degT {w : List Rat} (T : Finset (Vertex w)) (x : Vertex w) : Rat :=
  ∑ i ∈ Finset.range w.length, if flipAt i w x ∈ T then weightAt i w else 0

/-- The `b`-slice of `T`, as a finset of sub-vertices. -/
def sliceFinset {w : List Rat} (b : Bool) (T : Finset (Bool × Vertex w)) : Finset (Vertex w) :=
  (T.filter fun p => p.1 = b).image Prod.snd

lemma mem_sliceFinset {w : List Rat} {b : Bool} {T : Finset (Bool × Vertex w)} {y : Vertex w} :
    y ∈ sliceFinset b T ↔ (b, y) ∈ T := by
  constructor
  · intro h
    obtain ⟨p, hp, hpy⟩ := Finset.mem_image.mp h
    rw [Finset.mem_filter] at hp
    obtain ⟨hpT, hb⟩ := hp
    have hpe : p = (b, y) := Prod.ext hb hpy
    rw [hpe] at hpT
    exact hpT
  · intro h
    refine Finset.mem_image.mpr ⟨(b, y), ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨h, rfl⟩

/-- Peeling one coordinate off `degT`, matching the recursion of `D`. -/
lemma degT_cons {a : Rat} {w : List Rat} {T : Finset (Vertex (a :: w))} {b : Bool} {z : Vertex w} :
    degT T (b, z) =
      (if (!b, z) ∈ T then a else 0) +
        ∑ i ∈ Finset.range w.length, if flipAt i w z ∈ sliceFinset b T then weightAt i w else 0 := by
  simp only [degT]
  rw [List.length_cons, Finset.sum_range_succ', add_comm]
  congr 1
  · split_ifs <;> first | rfl | contradiction
  · refine sum_congr rfl fun i _ => ?_
    simp only [flipAt, weightAt]
    by_cases h : flipAt i w z ∈ sliceFinset b T
    · have := (mem_sliceFinset (b := b) (T := T)).mp h
      simp [this, h]
    · have : ¬((b, flipAt i w z) ∈ T) := mt mem_sliceFinset.mpr h
      simp [h, this]

/-! ## §NeighborBound — triangle-inequality half of step 3 ("one heavy edge").

The key estimate: for nonnegative weights, a signal bounded by `M` and vanishing
outside `T` has signed neighbor sum `D f` bounded pointwise by `deg_T · M`. Both
This proves the estimate using a global bound, not the local maximum over
positive neighbors required for extracting a particular edge. -/

theorem abs_D_le (w : List Rat) {T : Finset (Vertex w)} {f : Signal w} {M : Rat}
    (hw : ∀ a ∈ w, 0 ≤ a) (hM : ∀ y, |f y| ≤ M) (hfT : ∀ x, x ∉ T → f x = 0)
    (x : Vertex w) : |D w f x| ≤ degT T x * M := by
  have key : ∀ (w : List Rat) (T : Finset (Vertex w)) (f : Signal w) (M : Rat),
      (∀ a ∈ w, 0 ≤ a) → (∀ y, |f y| ≤ M) → (∀ x, x ∉ T → f x = 0) →
      ∀ x : Vertex w, |D w f x| ≤ degT T x * M := by
    intro w
    induction w with
    | nil =>
      intro T f M hw hM hfT x
      have hdeg : degT T x = 0 := by
        show ∑ i ∈ Finset.range ([] : List Rat).length, _ = 0
        simp
      rw [show D [] f x = 0 from rfl, hdeg]
      simp
    | cons a w ih =>
      intro T f M hw hM hfT x
      have hw' : ∀ c ∈ w, 0 ≤ c := fun c hc => hw c (List.mem_cons.mpr (Or.inr hc))
      have ha : 0 ≤ a := hw a (List.mem_cons.mpr (Or.inl rfl))
      have hM0 : 0 ≤ M := by
        have := abs_nonneg (f (vertexInhab (a :: w)))
        linarith [hM (vertexInhab (a :: w))]
      change Bool × Vertex w at x
      rcases x with ⟨b, z⟩
      cases b
      · -- false branch: D (a::w) f (false,z) = D w (f∘(false,·)) z + a * f (true,z)
        have hsplit : D (a::w) f (false, z)
            = D w (fun y => f (false,y)) z + a * f (true,z) := by simp [D]
        have h1 : |D w (fun y => f (false,y)) z| ≤ degT (sliceFinset false T) z * M :=
          ih (sliceFinset false T) (fun y => f (false,y)) M hw' (fun y => hM (false, y))
            (fun y hy => hfT (false, y) (mt mem_sliceFinset.mpr hy)) z
        have h2 : |a * f (true,z)| ≤ if (!false, z) ∈ T then a * M else 0 := by
          have hn : (!false, z) = (true, z) := rfl
          rw [hn]
          by_cases hc : (true, z) ∈ T
          · rw [ite_eq_left hc]
            calc |a * f (true,z)| = |a| * |f (true,z)| := abs_mul ..
              _ = a * |f (true,z)| := by rw [abs_of_nonneg ha]
              _ ≤ a * M := mul_le_mul_of_nonneg_left (hM (true,z)) ha
          · rw [ite_eq_right hc]
            have hf0 : f (true,z) = 0 := hfT (true,z) hc
            simp [hf0]
        have hdeg : degT T (false, z)
            = (if (!false, z) ∈ T then a else 0) + degT (sliceFinset false T) z :=
          degT_cons (a := a) (b := false) (z := z) (T := T)
        rw [hsplit]
        calc |D w (fun y => f (false,y)) z + a * f (true,z)|
            ≤ |D w (fun y => f (false,y)) z| + |a * f (true,z)| := abs_add_le ..
          _ ≤ degT (sliceFinset false T) z * M
              + (if (!false, z) ∈ T then a * M else 0) := add_le_add h1 h2
          _ = (degT (sliceFinset false T) z
              + (if (!false, z) ∈ T then a else 0)) * M := by split <;> ring
          _ = degT T (false,z) * M := by rw [hdeg, add_comm]
      · -- true branch: D (a::w) f (true,z) = a * f (false,z) − D w (f∘(true,·)) z
        have hsplit : D (a::w) f (true, z)
            = a * f (false,z) - D w (fun y => f (true,y)) z := by simp [D]
        have h1 : |D w (fun y => f (true,y)) z| ≤ degT (sliceFinset true T) z * M :=
          ih (sliceFinset true T) (fun y => f (true,y)) M hw' (fun y => hM (true, y))
            (fun y hy => hfT (true, y) (mt mem_sliceFinset.mpr hy)) z
        have h2 : |a * f (false,z)| ≤ if (!true, z) ∈ T then a * M else 0 := by
          have hn : (!true, z) = (false, z) := rfl
          rw [hn]
          by_cases hc : (false, z) ∈ T
          · rw [ite_eq_left hc]
            calc |a * f (false,z)| = |a| * |f (false,z)| := abs_mul ..
              _ = a * |f (false,z)| := by rw [abs_of_nonneg ha]
              _ ≤ a * M := mul_le_mul_of_nonneg_left (hM (false,z)) ha
          · rw [ite_eq_right hc]
            have hf0 : f (false,z) = 0 := hfT (false,z) hc
            simp [hf0]
        have hdeg : degT T (true, z)
            = (if (!true, z) ∈ T then a else 0) + degT (sliceFinset true T) z :=
          degT_cons (a := a) (b := true) (z := z) (T := T)
        rw [hsplit]
        calc |a * f (false,z) - D w (fun y => f (true,y)) z|
            = |a * f (false,z) + -(D w (fun y => f (true,y)) z)| := by rw [sub_eq_add_neg]
          _ ≤ |a * f (false,z)| + |-(D w (fun y => f (true,y)) z)| := abs_add_le ..
          _ = |a * f (false,z)| + |D w (fun y => f (true,y)) z| := by rw [abs_neg]
          _ ≤ (if (!true, z) ∈ T then a * M else 0)
              + degT (sliceFinset true T) z * M := add_le_add h2 h1
          _ = ((if (!true, z) ∈ T then a else 0)
              + degT (sliceFinset true T) z) * M := by split <;> ring
          _ = degT T (true,z) * M := by rw [hdeg]
  exact key w T f M hw hM hfT x

/-! ## §LocalNeighborBound — local positive-neighbor estimate (paper.md §2).

`abs_D_le` bounds every value of `D f` by one global `M`. The edge-extraction
argument instead needs, at the chosen vertex `x`, a bound expressed through the
largest `|f|` among the positive-weight neighbours of `x` inside `T`: only those
vertices can contribute nonzero terms to `D w f x`. -/

theorem abs_D_le_local (w : List Rat) {T : Finset (Vertex w)} {f : Signal w} {Mloc : Rat}
    (hw : ∀ a ∈ w, 0 ≤ a) (hfT : ∀ x, x ∉ T → f x = 0) (x : Vertex w)
    (hloc : ∀ i, 0 < weightAt i w → flipAt i w x ∈ T → |f (flipAt i w x)| ≤ Mloc) :
    |D w f x| ≤ degT T x * Mloc := by
  have key : ∀ (w : List Rat) (T : Finset (Vertex w)) (f : Signal w) (Mloc : Rat),
      (∀ a ∈ w, 0 ≤ a) → (∀ x, x ∉ T → f x = 0) →
      ∀ x : Vertex w, (∀ i, 0 < weightAt i w → flipAt i w x ∈ T → |f (flipAt i w x)| ≤ Mloc) →
        |D w f x| ≤ degT T x * Mloc := by
    intro w
    induction w with
    | nil =>
      intro T f Mloc hw hfT x hloc
      have hdeg : degT T x = 0 := by
        show ∑ i ∈ Finset.range ([] : List Rat).length, _ = 0
        simp
      rw [show D [] f x = 0 from rfl, hdeg]
      simp
    | cons a w ih =>
      intro T f Mloc hw hfT x hloc
      have hw' : ∀ c ∈ w, 0 ≤ c := fun c hc => hw c (List.mem_cons.mpr (Or.inr hc))
      have ha : 0 ≤ a := hw a (List.mem_cons.mpr (Or.inl rfl))
      change Bool × Vertex w at x
      rcases x with ⟨b, z⟩
      cases b
      · -- false branch: D (a::w) f (false,z) = D w (f∘(false,·)) z + a * f (true,z)
        have hsplit : D (a::w) f (false, z)
            = D w (fun y => f (false,y)) z + a * f (true,z) := by simp [D]
        have hloc_slice : ∀ i, 0 < weightAt i w → flipAt i w z ∈ sliceFinset false T →
            |f (false, flipAt i w z)| ≤ Mloc := by
          intro i hi hmem
          exact hloc (i + 1) hi ((mem_sliceFinset (b := false) (T := T)).mp hmem)
        have h1 : |D w (fun y => f (false,y)) z| ≤ degT (sliceFinset false T) z * Mloc :=
          ih (sliceFinset false T) (fun y => f (false,y)) Mloc hw'
            (fun y hy => hfT (false, y) (mt mem_sliceFinset.mpr hy)) z hloc_slice
        have h2 : |a * f (true,z)| ≤ if (!false, z) ∈ T then a * Mloc else 0 := by
          have hn : (!false, z) = (true, z) := rfl
          rw [hn]
          by_cases hc : (true, z) ∈ T
          · rw [ite_eq_left hc]
            by_cases ha0 : a = 0
            · simp [ha0]
            · have hpos : 0 < weightAt 0 (a :: w) := lt_of_le_of_ne ha (Ne.symm ha0)
              have hfb : |f (true,z)| ≤ Mloc := hloc 0 hpos hc
              calc |a * f (true,z)| = |a| * |f (true,z)| := abs_mul ..
                _ = a * |f (true,z)| := by rw [abs_of_nonneg ha]
                _ ≤ a * Mloc := mul_le_mul_of_nonneg_left hfb ha
          · rw [ite_eq_right hc]
            have hf0 : f (true,z) = 0 := hfT (true,z) hc
            simp [hf0]
        have hdeg : degT T (false, z)
            = (if (!false, z) ∈ T then a else 0) + degT (sliceFinset false T) z :=
          degT_cons (a := a) (b := false) (z := z) (T := T)
        rw [hsplit]
        calc |D w (fun y => f (false,y)) z + a * f (true,z)|
            ≤ |D w (fun y => f (false,y)) z| + |a * f (true,z)| := abs_add_le ..
          _ ≤ degT (sliceFinset false T) z * Mloc
              + (if (!false, z) ∈ T then a * Mloc else 0) := add_le_add h1 h2
          _ = (degT (sliceFinset false T) z
              + (if (!false, z) ∈ T then a else 0)) * Mloc := by split <;> ring
          _ = degT T (false,z) * Mloc := by rw [hdeg, add_comm]
      · -- true branch: D (a::w) f (true,z) = a * f (false,z) − D w (f∘(true,·)) z
        have hsplit : D (a::w) f (true, z)
            = a * f (false,z) - D w (fun y => f (true,y)) z := by simp [D]
        have hloc_slice : ∀ i, 0 < weightAt i w → flipAt i w z ∈ sliceFinset true T →
            |f (true, flipAt i w z)| ≤ Mloc := by
          intro i hi hmem
          exact hloc (i + 1) hi ((mem_sliceFinset (b := true) (T := T)).mp hmem)
        have h1 : |D w (fun y => f (true,y)) z| ≤ degT (sliceFinset true T) z * Mloc :=
          ih (sliceFinset true T) (fun y => f (true,y)) Mloc hw'
            (fun y hy => hfT (true, y) (mt mem_sliceFinset.mpr hy)) z hloc_slice
        have h2 : |a * f (false,z)| ≤ if (!true, z) ∈ T then a * Mloc else 0 := by
          have hn : (!true, z) = (false, z) := rfl
          rw [hn]
          by_cases hc : (false, z) ∈ T
          · rw [ite_eq_left hc]
            by_cases ha0 : a = 0
            · simp [ha0]
            · have hpos : 0 < weightAt 0 (a :: w) := lt_of_le_of_ne ha (Ne.symm ha0)
              have hfb : |f (false,z)| ≤ Mloc := hloc 0 hpos hc
              calc |a * f (false,z)| = |a| * |f (false,z)| := abs_mul ..
                _ = a * |f (false,z)| := by rw [abs_of_nonneg ha]
                _ ≤ a * Mloc := mul_le_mul_of_nonneg_left hfb ha
          · rw [ite_eq_right hc]
            have hf0 : f (false,z) = 0 := hfT (false,z) hc
            simp [hf0]
        have hdeg : degT T (true, z)
            = (if (!true, z) ∈ T then a else 0) + degT (sliceFinset true T) z :=
          degT_cons (a := a) (b := true) (z := z) (T := T)
        rw [hsplit]
        calc |a * f (false,z) - D w (fun y => f (true,y)) z|
            = |a * f (false,z) + -(D w (fun y => f (true,y)) z)| := by rw [sub_eq_add_neg]
          _ ≤ |a * f (false,z)| + |-(D w (fun y => f (true,y)) z)| := abs_add_le ..
          _ = |a * f (false,z)| + |D w (fun y => f (true,y)) z| := by rw [abs_neg]
          _ ≤ (if (!true, z) ∈ T then a * Mloc else 0)
              + degT (sliceFinset true T) z * Mloc := add_le_add h2 h1
          _ = ((if (!true, z) ∈ T then a else 0)
              + degT (sliceFinset true T) z) * Mloc := by split <;> ring
          _ = degT T (true,z) * Mloc := by rw [hdeg]
  exact key w T f Mloc hw hfT x hloc

end Neighbor

#print axioms Neighbor.card_vertex
#print axioms Neighbor.degT_cons
#print axioms Neighbor.abs_D_le
#print axioms Neighbor.abs_D_le_local

end
