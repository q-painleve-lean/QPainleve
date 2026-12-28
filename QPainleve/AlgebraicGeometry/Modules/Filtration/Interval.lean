/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Product
public import QPainleve.AlgebraicGeometry.VectorBundle.ShortExact
public import Mathlib.Data.Int.Interval
import QPainleve.AlgebraicGeometry.VectorBundle.Zero
import Mathlib.Order.SuccPred.Int
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-! # Bundle ranks on intervals of a decreasing filtration -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Subobject

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {M : Y.Modules}

namespace Filtration

section

variable {P : ℤ → Subobject M} (ha : Antitone P) {l r : ℤ}

include ha

/-- A finite interval of bundle grades is a bundle, with rank the sum of
the grade ranks in the interval. No condition on the other grades is used. -/
theorem interval_rank_eq_sum (d : ℤ → ℕ)
    (hg : ∀ i ∈ Finset.Ico l r, isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha (Int.le_add_one (le_refl i)))))) (h : l ≤ r) :
    isVectorBundleOfRank Y (∑ i ∈ Finset.Ico l r, d i) (cokernel (ofLE _ _ (ha h))) := by
  induction r using Int.inductionOn' (b := l) with
  | pred r hr => omega
  | zero =>
    rw [ofLE_refl, Finset.Ico_self, Finset.sum_empty]
    exact isVectorBundleOfRank_of_isZero (isZero_cokernel_of_epi _)
  | succ r hr ih =>
    have h₁ := hg r (Finset.mem_Ico.mpr ⟨hr, by omega⟩)
    have h₂ := ih (fun i hi ↦ hg i (Finset.Ico_subset_Ico_right (by omega) hi)) hr
    rw [← Finset.insert_Ico_right_eq_Ico_add_one hr, Finset.sum_insert (by simp),
      ← ofLE_comp_ofLE _ (P r) _ (ha (Int.le_add_one (le_refl r))) (ha hr)]
    exact isVectorBundleOfRank_X₂_of_shortExact
      (TauCeti.cokernelCompSequence_shortExact _ _) h₁ h₂

/-- Constant grade rank gives length times rank. -/
theorem interval_rank (d : ℕ)
    (hg : ∀ i ∈ Finset.Ico l r, isVectorBundleOfRank Y d
      (cokernel (ofLE _ _ (ha (Int.le_add_one (le_refl i)))))) (h : l ≤ r) :
    isVectorBundleOfRank Y ((r - l).toNat * d) (cokernel (ofLE _ _ (ha h))) := by
  simpa only [Finset.sum_const, Int.card_Ico, smul_eq_mul] using
    interval_rank_eq_sum ha (fun _ ↦ d) hg h

end

variable {I : Type*} [Fintype I] {d : I → ℕ}
variable {P : I → ℤ → Subobject M} {l c : I → ℤ}

/-- The direct product of the interval bundles between two cuts. -/
theorem interval_product_rank (ha : ∀ i, Antitone (P i)) (h : l ≤ c)
    (hg : ∀ i, ∀ n ∈ Finset.Ico (l i) (c i), isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n)))))) :
    isVectorBundleOfRank Y (∑ i, (c i - l i).toNat * d i)
      (∏ᶜ fun i ↦ cokernel (ofLE _ _ (ha i (h i)))) :=
  isVectorBundleOfRank_product fun i ↦ interval_rank (ha i) (d i) (hg i) (h i)

end Filtration

end AlgebraicGeometry.Scheme.Modules
