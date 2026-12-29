/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Euler
import TauCeti.Algebra.Category.ModuleCat.Finrank

/-! # Euler characteristics of objects in nonnegative degrees -/

public section

open CategoryTheory Module

universe u w

namespace DerivedCategory

variable {R : Type*} [Ring R] [Nontrivial R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- For a complex concentrated in nonnegative degrees the alternating sum
over all integers can be computed over the natural numbers. -/
theorem homologyEulerChar_eq_finsum_nat_of_isGE_zero
    (K : DerivedCategory (ModuleCat.{u} R)) [K.IsGE 0] :
    homologyEulerChar K = ∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
      finrank R ((homologyFunctor (ModuleCat R) n).obj K) := by
  let f (i : ℤ) := (i.negOnePow : ℤ) * finrank R ((homologyFunctor (ModuleCat R) i).obj K)
  have he : (Set.range (Nat.cast : ℕ → ℤ)).indicator f = f := by
    ext i
    apply Set.indicator_apply_eq_self.mpr
    intro hi
    have h : i < 0 := lt_of_not_ge fun h ↦ hi ⟨i.toNat, Int.toNat_of_nonneg h⟩
    simp [f, ModuleCat.finrank_eq_zero_of_isZero (isZero_of_isGE K 0 i h)]
  rw [homologyEulerChar_def]
  change (∑ᶠ i, f i) = _
  rw [← he, ← finsum_mem_def, finsum_mem_range (Nat.cast_injective (R := ℤ))]
  exact finsum_congr fun n ↦ by simp only [f, Int.coe_negOnePow_natCast]

end DerivedCategory
