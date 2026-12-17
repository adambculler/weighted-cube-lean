import Neighbor
import SupportedSignal

/-! ## §HeavyEdge — the single heavy-edge lemma of paper.md §2, assembled from checked parts:
the supported-signal lemma (pass-02) and the local positive-neighbor estimate
`Neighbor.abs_D_le_local` (this pass). -/

noncomputable section

open Finset Neighbor

namespace HeavyEdge

/-! ### Helper facts about weights, energies and `degT`. -/

theorem energy_nonneg (w : List Rat) (hw : ∀ a ∈ w, 0 ≤ a) : 0 ≤ energy w := by
  induction w with
  | nil => simp [energy]
  | cons a w ih =>
    have ha : 0 ≤ a := hw a (List.mem_cons.mpr (Or.inl rfl))
    have hw' : ∀ c ∈ w, 0 ≤ c := fun c hc => hw c (List.mem_cons.mpr (Or.inr hc))
    simp [energy]
    exact add_nonneg (mul_nonneg ha ha) (ih hw')

theorem weightAt_nonneg (w : List Rat) (i : Nat) (hw : ∀ a ∈ w, 0 ≤ a) :
    0 ≤ weightAt i w := by
  induction w generalizing i with
  | nil => simp [weightAt]
  | cons a w ih =>
    cases i with
    | zero =>
      have : weightAt 0 (a :: w) = a := rfl
      rw [this]
      exact hw a (List.mem_cons.mpr (Or.inl rfl))
    | succ i =>
      have : weightAt (i + 1) (a :: w) = weightAt i w := rfl
      rw [this]
      exact ih i (fun c hc => hw c (List.mem_cons.mpr (Or.inr hc)))

theorem weightAt_eq_zero (w : List Rat) (i : Nat) (h : w.length ≤ i) : weightAt i w = 0 := by
  induction w generalizing i with
  | nil => simp [weightAt]
  | cons a w ih =>
    cases i with
    | zero => exact absurd h (by simp only [List.length_cons]; omega)
    | succ i =>
      have : weightAt (i + 1) (a :: w) = weightAt i w := rfl
      rw [this]
      exact ih i (by simp only [List.length_cons] at h; omega)

theorem lt_length_of_weightAt_pos (w : List Rat) (i : Nat) (h : 0 < weightAt i w) :
    i < w.length :=
  Nat.lt_of_not_ge fun hge => by
    have := weightAt_eq_zero w i hge
    rw [this] at h
    exact lt_irrefl _ h

theorem degT_nonneg (w : List Rat) (hw : ∀ a ∈ w, 0 ≤ a) (T : Finset (Vertex w))
    (x : Vertex w) : 0 ≤ degT T x := by
  show 0 ≤ ∑ i ∈ Finset.range w.length, if flipAt i w x ∈ T then weightAt i w else 0
  apply sum_nonneg
  intro i _
  split
  · exact weightAt_nonneg w i hw
  · exact le_refl 0

/-! ### The signed neighbor operator as a ℚ-linear map. -/

def Dlin (w : List Rat) : (Vertex w → ℚ) →ₗ[ℚ] Vertex w → ℚ where
  toFun := D w
  map_add' f g := by
    funext v
    have e : (fun y => 1 * f y + 1 * g y) = f + g := by funext y; simp
    have key := linear w f g 1 1 v
    rw [e] at key
    simpa using key
  map_smul' c f := by
    funext v
    have key := linear w f (0 : Vertex w → ℚ) c 0 v
    have e : (fun y => c * f y + 0 * (0 : Vertex w → ℚ) y) = c • f := by funext y; simp
    rw [e] at key
    simpa using key

/-! ### Cardinality bridge: paper form |T| > 2^(n-1) to the subtype form of pass-02. -/

theorem card_gt_compl (w : List Rat) (hw : ∀ a ∈ w, 0 ≤ a) (hE : 0 < energy w)
    (T : Finset (Vertex w)) (hT : T.card > 2 ^ (w.length - 1)) :
    Fintype.card {i // i ∈ T} > Fintype.card {j // j ∉ T} := by
  have h1 : Fintype.card {i : Vertex w // i ∈ T} = T.card := by simp
  have h2 : Fintype.card {j : Vertex w // j ∉ T} = Fintype.card (Vertex w) - T.card := by
    simp [h1]
  have hn : 1 ≤ w.length := by
    by_contra h
    have hle : w.length = 0 := by omega
    cases w with
    | nil => simp [energy] at hE
    | cons a w' => simp only [List.length_cons] at hle; omega
  have hpow : 2 ^ w.length = 2 ^ (w.length - 1) * 2 := by
    have := pow_succ 2 (w.length - 1)
    rwa [Nat.sub_add_cancel hn] at this
  rw [h1, h2, card_vertex]
  omega

/-! ### The single heavy-edge lemma (paper.md §2). -/

/-- Every `T` with `|T| > 2^(n-1)` contains a positive-weight edge `xy`: there are
endpoints `x, y ∈ T` with `y = flipAt i w x` for a coordinate `i` of positive weight,
and `d_T(x) d_T(y) ≥ E`. -/
theorem exists_heavy_edge (w : List Rat) (hw : ∀ a ∈ w, 0 ≤ a) (hE : 0 < energy w)
    (T : Finset (Vertex w)) (hT : T.card > 2 ^ (w.length - 1)) :
    ∃ (x y : Vertex w) (i : Nat), x ∈ T ∧ y ∈ T ∧ y = flipAt i w x ∧ 0 < weightAt i w ∧
      energy w ≤ degT T x * degT T y := by
  classical
  -- Supported signal with D-image also supported on T (pass-02 rank-nullity lemma).
  obtain ⟨f, hf0, hfT, hgT⟩ :=
    SupportedSignal.exists_nonzero_supported_signal (Dlin w) T (card_gt_compl w hw hE T hT)
  have hgvT : ∀ x, x ∉ T → D w f x = 0 := fun x hx => hgT x hx
  -- Global maximizer x of |f| over all vertices; M = |f x|.
  let vals : Finset ℚ := image (fun v : Vertex w => |f v|) univ
  have hvals : vals.Nonempty := image_nonempty.mpr univ_nonempty
  let M : ℚ := vals.max' hvals
  obtain ⟨x, -, hfx⟩ := mem_image.mp (max'_mem vals hvals)
  have hfx' : |f x| = M := hfx
  have hMmax : ∀ y : Vertex w, |f y| ≤ M := by
    intro y
    exact le_max' vals _ (mem_image.mpr ⟨y, mem_univ y, rfl⟩)
  have hex : ∃ v, f v ≠ 0 := by
    by_contra h
    apply hf0
    apply funext
    intro v
    exact Classical.byContradiction fun hv => h ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hex
  have hMpos : 0 < M := lt_of_lt_of_le (abs_pos.mpr hv) (hMmax v)
  have hxT : x ∈ T := by
    by_contra hx'
    have hfz : f x = 0 := hfT x hx'
    have hM0 : M = 0 := by rw [← hfx']; simp [hfz]
    rw [hM0] at hMpos
    exact lt_irrefl _ hMpos
  -- |D (D f) x| = E * M, by the checked square identity.
  have hEM : |D w (D w f) x| = energy w * M := by
    rw [square, abs_mul, abs_of_nonneg (energy_nonneg w hw), hfx']
  -- Positive-weight neighbors of x inside T; Mloc = max |D f| among them.
  let P := filter (fun i => 0 < weightAt i w ∧ flipAt i w x ∈ T) (range w.length)
  by_cases hP : P.Nonempty
  · let nvals := image (fun i => |D w f (flipAt i w x)|) P
    have hnvals : nvals.Nonempty := image_nonempty.mpr hP
    let Mloc := nvals.max' hnvals
    have hloc : ∀ i, 0 < weightAt i w → flipAt i w x ∈ T → |D w f (flipAt i w x)| ≤ Mloc := by
      intro i hi hmem
      have hilten : i < w.length := lt_length_of_weightAt_pos w i hi
      have hiP : i ∈ P := mem_filter.mpr ⟨mem_range.mpr hilten, hi, hmem⟩
      exact le_max' nvals _ (mem_image.mpr ⟨i, hiP, rfl⟩)
    -- LOCAL estimate at x (this pass), then E * M ≤ d_T(x) * Mloc.
    have hkey : |D w (D w f) x| ≤ degT T x * Mloc :=
      abs_D_le_local w hw hgvT x hloc
    rw [hEM] at hkey
    -- Extract the neighbor y attaining Mloc.
    obtain ⟨i, hiP, hgi⟩ := mem_image.mp (max'_mem nvals hnvals)
    have hgi' : |D w f (flipAt i w x)| = Mloc := hgi
    have hi0 : 0 < weightAt i w := (mem_filter.mp hiP).2.1
    have himem : flipAt i w x ∈ T := (mem_filter.mp hiP).2.2
    -- GLOBAL estimate at y (pass-04 bound), then cancel M > 0.
    have hyb : |D w f (flipAt i w x)| ≤ degT T (flipAt i w x) * M :=
      abs_D_le w hw hMmax hfT (flipAt i w x)
    have hdegx : 0 ≤ degT T x := degT_nonneg w hw T x
    have hchain : energy w * M ≤ degT T x * degT T (flipAt i w x) * M := by
      calc energy w * M ≤ degT T x * Mloc := hkey
        _ = degT T x * |D w f (flipAt i w x)| := by rw [hgi']
        _ ≤ degT T x * (degT T (flipAt i w x) * M) :=
          mul_le_mul_of_nonneg_left hyb hdegx
        _ = degT T x * degT T (flipAt i w x) * M := by ring
    have hfin : energy w ≤ degT T x * degT T (flipAt i w x) :=
      le_of_mul_le_mul_right hchain hMpos
    exact ⟨x, flipAt i w x, i, hxT, himem, rfl, hi0, hfin⟩
  · -- No positive-weight neighbor of x inside T: the local estimate with Mloc = 0
    -- forces D (D f) x = 0, contradicting E * M > 0.
    have hloc0 : ∀ i, 0 < weightAt i w → flipAt i w x ∈ T → |D w f (flipAt i w x)| ≤ 0 := by
      intro i hi hmem
      exfalso
      exact hP ⟨i, mem_filter.mpr ⟨mem_range.mpr (lt_length_of_weightAt_pos w i hi), hi, hmem⟩⟩
    have hkey : |D w (D w f) x| ≤ degT T x * 0 :=
      abs_D_le_local w hw hgvT x hloc0
    rw [hEM] at hkey
    have hpos : 0 < energy w * M := mul_pos hE hMpos
    have hle0 : energy w * M ≤ 0 := by simpa using hkey
    exact absurd (lt_of_lt_of_le hpos hle0) (lt_irrefl _)

end HeavyEdge
#print axioms HeavyEdge.exists_heavy_edge
#check @HeavyEdge.exists_heavy_edge
