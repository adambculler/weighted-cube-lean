import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card

open Finset

namespace CoverMatching
variable {α : Type*} {L R : Finset α} {E : α → α → Prop} {k : ℕ}

/-- A cover bound gives an injection after adding `L.card - k` shared slots. -/
theorem paddedInjection
    (bound : ∀ C : Finset α,
      (∀ x ∈ L, ∀ y ∈ R, E x y → x ∈ C ∨ y ∈ C) → k ≤ C.card) :
    k ≤ L.card ∧ ∃ f : ↥L → α ⊕ Fin (L.card - k), Function.Injective f ∧
      ∀ x y, f x = Sum.inl y → y ∈ R ∧ E x y := by
  classical
  have hk := bound L (fun _ hx _ _ _ => Or.inl hx)
  refine ⟨hk, ?_⟩
  let N : ↥L → Finset α := fun x => R.filter (E x)
  let D : Finset (Fin (L.card - k)) := univ
  let T := fun x => (N x).disjSum D
  have hall : ∀ S : Finset ↥L, S.card ≤ (S.biUnion T).card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    let A := (univ \ S).image (fun x : ↥L => x.val)
    have hc : k ≤ (A ∪ S.biUnion N).card := by
      apply bound
      intro x hx y hy hxy
      by_cases h : (⟨x,hx⟩ : ↥L) ∈ S
      · exact Or.inr (mem_union_right _ (mem_biUnion.mpr
          ⟨⟨x,hx⟩, h, mem_filter.mpr ⟨hy, hxy⟩⟩))
      · exact Or.inl (mem_union_left _ (mem_image.mpr
          ⟨⟨x,hx⟩, mem_sdiff.mpr ⟨mem_univ _, h⟩, rfl⟩))
    have hcount := hc.trans (card_union_le _ _)
    have hA : A.card = L.card - S.card := by
      unfold A
      rw [card_image_of_injective _ Subtype.val_injective,
        card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_coe]
    have hs := card_le_card (subset_univ S)
    rw [card_univ, Fintype.card_coe] at hs
    have sub : (S.biUnion N).disjSum D ⊆ S.biUnion T := by
      rintro (y | d) h
      · obtain ⟨x, hx, hy⟩ := mem_biUnion.mp (inl_mem_disjSum.mp h)
        exact mem_biUnion.mpr ⟨x, hx, inl_mem_disjSum.mpr hy⟩
      · exact mem_biUnion.mpr ⟨a, ha, inr_mem_disjSum.mpr (mem_univ d)⟩
    refine le_trans ?_ (card_le_card sub)
    rw [card_disjSum, show D.card = L.card - k by simp [D]]
    omega
  obtain ⟨f, hf, ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  refine ⟨f, hf, ?_⟩
  intro x y h
  have hm := ht x
  rw [h] at hm
  exact mem_filter.mp (inl_mem_disjSum.mp hm)

/-- A lower bound for every vertex cover implies a matching of at least that size.
The two projections are injective separately, even without disjoint sides. -/
theorem of_cover_bound
    (bound : ∀ C : Finset α,
      (∀ x ∈ L, ∀ y ∈ R, E x y → x ∈ C ∨ y ∈ C) → k ≤ C.card) :
    ∃ M : Finset (α × α), k ≤ M.card ∧
      (∀ p ∈ M, p.1 ∈ L ∧ p.2 ∈ R ∧ E p.1 p.2) ∧
      Set.InjOn Prod.fst (↑M : Set (α × α)) ∧ Set.InjOn Prod.snd (↑M : Set (α × α)) := by
  classical
  obtain ⟨hk, f, hf, he⟩ := paddedInjection bound
  let M := (L ×ˢ R).filter (fun p => ∃ x : ↥L, x.val = p.1 ∧ f x = Sum.inl p.2)
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · let D : Finset (Fin (L.card - k)) := univ
    have sub : univ.image f ⊆ (M.image Prod.snd).disjSum D := by
      intro z hz
      obtain ⟨x, _, rfl⟩ := mem_image.mp hz
      cases h : f x with
      | inl y =>
        apply inl_mem_disjSum.mpr
        exact mem_image.mpr ⟨(x.val, y), mem_filter.mpr
          ⟨mem_product.mpr ⟨x.property, (he x y h).1⟩, x, rfl, h⟩, rfl⟩
      | inr d => exact inr_mem_disjSum.mpr (mem_univ d)
    have hc := card_le_card sub
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_coe,
      card_disjSum, show D.card = L.card - k by simp [D]] at hc
    have hi : (M.image Prod.snd).card ≤ M.card := card_image_le
    omega
  · intro p hp
    obtain ⟨h, x, hx, hy⟩ := mem_filter.mp hp
    exact ⟨(mem_product.mp h).1, (mem_product.mp h).2, hx ▸ (he x p.2 hy).2⟩
  · intro p hp q hq h
    obtain ⟨_, x, hx, fx⟩ := mem_filter.mp (show p ∈ M from hp)
    obtain ⟨_, y, hy, fy⟩ := mem_filter.mp (show q ∈ M from hq)
    have e : x = y := Subtype.ext (hx.trans (h.trans hy.symm))
    subst y
    exact Prod.ext h (Sum.inl.inj (fx.symm.trans fy))
  · intro p hp q hq h
    obtain ⟨_, x, hx, fx⟩ := mem_filter.mp (show p ∈ M from hp)
    obtain ⟨_, y, hy, fy⟩ := mem_filter.mp (show q ∈ M from hq)
    have e : x = y := hf (fx.trans ((congrArg Sum.inl h).trans fy.symm))
    subst y
    exact Prod.ext (hx.symm.trans hy) h

/-- On disjoint sides, no left endpoint equals any right endpoint either. -/
theorem matching_of_cover_bound (lr : Disjoint L R)
    (bound : ∀ C : Finset α,
      (∀ x ∈ L, ∀ y ∈ R, E x y → x ∈ C ∨ y ∈ C) → k ≤ C.card) :
    ∃ M : Finset (α × α), k ≤ M.card ∧
      (∀ p ∈ M, p.1 ∈ L ∧ p.2 ∈ R ∧ E p.1 p.2) ∧
      Set.InjOn Prod.fst (↑M : Set (α × α)) ∧ Set.InjOn Prod.snd (↑M : Set (α × α)) ∧
      ∀ p ∈ M, ∀ q ∈ M, p.1 ≠ q.2 := by
  obtain ⟨M, hm, he, hl, hr⟩ := of_cover_bound bound
  refine ⟨M, hm, he, hl, hr, ?_⟩
  intro p hp q hq eq
  exact disjoint_left.mp lr (he p hp).1 (eq.symm ▸ (he q hq).2.1)

#print axioms paddedInjection
#check of_cover_bound
#print axioms of_cover_bound
#check matching_of_cover_bound
#print axioms matching_of_cover_bound

end CoverMatching
