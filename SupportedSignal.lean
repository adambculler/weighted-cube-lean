import Mathlib

/-!
# Supported-signal lemma (cube proof, step 2)

Finite vertex set `ι`, rational signals `V = ι → ℚ`, rational linear operator
`D : V →ₗ[ℚ] V`. If `T ⊆ ι` is larger than its complement, there is a nonzero
signal `f` vanishing outside `T` whose image `D f` also vanishes outside `T`.

Proof (rank–nullity): signals supported on `T` form a space of dimension `|T|`;
requiring `D f` to vanish off `T` imposes only `|Tᶜ|` homogeneous linear
equations. Since `|T| > |Tᶜ|`, the kernel of that equation map is nonzero.

Models step 2 of the one-edge argument for an arbitrary
finite index type and arbitrary rational linear operator; no cube structure used.
-/

noncomputable section

open Finset LinearMap Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace SupportedSignal

/-- Extend a signal defined on `T` by zeros. -/
def extZero (T : Finset ι) : (T → ℚ) →ₗ[ℚ] (ι → ℚ) where
  toFun g := fun i => if h : i ∈ T then g ⟨i, h⟩ else 0
  map_add' g₁ g₂ := by
    ext i
    by_cases hi : i ∈ T <;> simp [hi]
  map_smul' c g := by
    ext i
    by_cases hi : i ∈ T <;> simp [hi]

/-- `D ∘ extZero`, read only on the complement of `T`. -/
def outEq (D : (ι → ℚ) →ₗ[ℚ] (ι → ℚ)) (T : Finset ι) :
    (T → ℚ) →ₗ[ℚ] ({j : ι // j ∉ T} → ℚ) where
  toFun g := fun j => D (extZero T g) j.val
  map_add' g₁ g₂ := by
    funext j
    show D (extZero T (g₁ + g₂)) ↑j = D (extZero T g₁) ↑j + D (extZero T g₂) ↑j
    rw [map_add, map_add, Pi.add_apply]
  map_smul' c g := by
    funext j
    show D (extZero T (c • g)) ↑j = c • D (extZero T g) ↑j
    rw [map_smul, map_smul, Pi.smul_apply]

/-- A linear map between finite-dimensional spaces with strictly smaller
codomain has a nonzero kernel element (rank–nullity). -/
theorem exists_nonzero_ker_of_finrank_lt {W V : Type*}
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (φ : W →ₗ[ℚ] V) (h : finrank ℚ V < finrank ℚ W) :
    ∃ w : W, w ≠ 0 ∧ φ w = 0 := by
  have hrnk : finrank ℚ ↥(range φ) + finrank ℚ ↥(ker φ) = finrank ℚ W :=
    finrank_range_add_finrank_ker φ
  have hle : finrank ℚ ↥(range φ) ≤ finrank ℚ V := by
    have h1 := Submodule.finrank_mono (s := range φ) (t := ⊤) le_top
    have h2 : finrank ℚ ↥(⊤ : Submodule ℚ V) = finrank ℚ V :=
      LinearEquiv.finrank_eq Submodule.topEquiv
    rw [← h2]
    exact h1
  have hpos : 0 < finrank ℚ ↥(ker φ) := by omega
  have hker : ker φ ≠ ⊥ := by
    intro hb
    rw [hb] at hpos
    simp only [finrank_bot] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hker
  exact ⟨w, hw0, LinearMap.mem_ker.mp hw⟩

omit [Fintype ι] [DecidableEq ι] in
theorem finrank_domain (T : Finset ι) :
    finrank ℚ (T → ℚ) = Fintype.card {i // i ∈ T} :=
  finrank_pi ℚ

theorem finrank_codomain (T : Finset ι) :
    finrank ℚ ({j : ι // j ∉ T} → ℚ) = Fintype.card {j // j ∉ T} :=
  finrank_pi ℚ

/-- **Supported-signal lemma.** If `T` is larger than its complement, some
nonzero signal supported on `T` has its `D`-image also supported on `T`. -/
theorem exists_nonzero_supported_signal
    (D : (ι → ℚ) →ₗ[ℚ] (ι → ℚ)) (T : Finset ι)
    (hT : Fintype.card {i // i ∈ T} > Fintype.card {j // j ∉ T}) :
    ∃ f : ι → ℚ, f ≠ 0 ∧ (∀ i ∉ T, f i = 0) ∧ (∀ i ∉ T, D f i = 0) := by
  have hdim : finrank ℚ ({j : ι // j ∉ T} → ℚ) < finrank ℚ (T → ℚ) := by
    rw [finrank_codomain, finrank_domain]
    exact hT
  obtain ⟨g, hg0, hgker⟩ := exists_nonzero_ker_of_finrank_lt (outEq D T) hdim
  refine ⟨extZero T g, ?_, ?_, ?_⟩
  · intro hf
    apply hg0
    have hge : ∀ x : T, g x = 0 := by
      intro x
      have h1 := congrFun hf (x.val : ι)
      have h2 : extZero T g (x.val : ι) = g x := by
        show (if h : (x.val : ι) ∈ T then g ⟨x.val, h⟩ else 0) = g x
        exact dite_eq_left x.property
      rw [h2] at h1
      simpa using h1
    ext x
    exact hge x
  · intro i hi
    show (if h : i ∈ T then g ⟨i, h⟩ else 0) = 0
    exact dite_eq_right hi
  · intro i hi
    have h2 : outEq D T g ⟨i, hi⟩ = 0 := congrFun hgker ⟨i, hi⟩
    have h3 : outEq D T g ⟨i, hi⟩ = D (extZero T g) i := rfl
    rw [← h3]
    exact h2

#print axioms exists_nonzero_supported_signal
#print axioms exists_nonzero_ker_of_finrank_lt

end SupportedSignal
end