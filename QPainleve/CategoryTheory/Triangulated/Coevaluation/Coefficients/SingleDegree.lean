/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Coefficients.Numerical
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Equivalence
import QPainleve.RingTheory.Spectrum.Prime.Rank

/-! # Recognizing a single coefficient of prescribed rank -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory

universe u w

namespace CategoryTheory

variable (k : Type u) [Field k] {C : Type*} [Category.{u} C] [Preadditive C] [Linear k C]
    [HasShift C ℤ] (E : C) (d : ℤ)
    [HasDerivedCategory.{w} (ModuleCat.{u} k)]

local notation "V" => coevaluationCoefficients k E d

variable (X : C)

/-- Concentration at i with rank r is equivalent to concentration of maps
to shifts of E in the complementary degree, with the same finite dimension. -/
theorem singleDegreeProperty_coevaluationCoefficients_iff (i : ℤ) (r : ℕ) :
    singleDegreeProperty k i r ((V).obj X) ↔
      (∀ n : ℤ, n ≠ d - i → Subsingleton (X ⟶ E⟦n⟧)) ∧
      Module.Finite k (X ⟶ E⟦d - i⟧) ∧ Module.finrank k (X ⟶ E⟦d - i⟧) = r := by
  let e := (coevaluationCoefficientsHomologyIso k E d X i).toLinearEquiv
  rw [singleDegreeProperty_iff_homology, TauCeti.CommAlgCat.finiteProjectiveOfRank_prop_iff,
    and_assoc (a := Module.Finite _ _), Module.finite_projective_rankAtStalk_iff_finrank,
    Module.Finite.equiv_iff e, e.finrank_eq, Module.finite_dual_iff, Subspace.dual_finrank_eq]
  simp only [isZero_homology_coevaluationCoefficients_iff]
  apply and_congr_left'
  rw [(Equiv.subLeft d).surjective.forall
    (p := fun n ↦ n ≠ d - i → Subsingleton (X ⟶ E⟦n⟧))]
  exact forall_congr' fun n ↦ imp_congr_left (by simp)

/-- A one-dimensional top Ext group with all other degrees zero contributes
one to the Euler characteristic after the compensating shift. -/
theorem homologyEulerChar_coevaluationCoefficients_eq_one
    (hz : ∀ n : ℤ, n ≠ d → Subsingleton (X ⟶ E⟦n⟧))
    (hr : Module.finrank k (X ⟶ E⟦d⟧) = 1) :
    homologyEulerChar ((V).obj X) = 1 := by
  rw [homologyEulerChar_coevaluationCoefficients]
  have h (n : ℤ) (hn : n ≠ d) :
      (n.negOnePow : ℤ) * Module.finrank k (X ⟶ E⟦n⟧) = 0 := by
    have := hz n hn
    simp [Module.finrank_zero_of_subsingleton]
  rw [finsum_eq_single _ d h, hr]
  simp [← Units.val_mul, Int.units_mul_self]

end CategoryTheory
