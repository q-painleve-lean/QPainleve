/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.HomologicalComplex.Double
public import QPainleve.CategoryTheory.Subobject.Diagonal.Ambient
public import QPainleve.CategoryTheory.Subobject.Diagonal.Naturality
public import TauCeti.Algebra.Homology.CochainComplex.Double

/-! # The finite interval as a subcomplex of the diagonal -/

public noncomputable section

open CategoryTheory.Limits HomologicalComplex

universe w

namespace CategoryTheory.Subobject

variable {C : Type*} [Category* C] [Abelian C] [LocallySmall.{w} C] [WellPowered.{w} C]
    [HasWidePullbacks.{w} C] [HasCoproducts.{w} C] {M : C}
    {I : Type*} [HasProductsOfShape I C]
    {U V W : I → Subobject M} (h : U ≤ V) (k : V ≤ W)

/-- The map of complexes given by inclusion of the intersection in the ambient
object and inclusion of the intervals in the principal parts. -/
def intervalToDiagonal :
    double (intervalRestriction h) ComplexShape.up_rel_zero_one ⟶
      double (quotientDiagonal U) ComplexShape.up_rel_zero_one :=
  doubleMap _ zero_ne_one _ _ (isPullback_quotientDiagonal h).w

theorem intervalToDiagonal_def :
    intervalToDiagonal h =
      doubleMap ComplexShape.up_rel_zero_one zero_ne_one _ _ (isPullback_quotientDiagonal h).w :=
  (rfl)

@[simp] theorem intervalToDiagonal_f₀ :
    (intervalToDiagonal h).f 0 =
      (doubleXIso₀ (intervalRestriction h) ComplexShape.up_rel_zero_one).hom ≫
        (⨅ i, V i : Subobject M).arrow ≫
        (doubleXIso₀ (quotientDiagonal U) ComplexShape.up_rel_zero_one).inv := by
  rw [intervalToDiagonal_def, doubleMap_f₀]

@[simp] theorem intervalToDiagonal_f₁ :
    (intervalToDiagonal h).f 1 =
      (doubleXIso₁ (intervalRestriction h) ComplexShape.up_rel_zero_one zero_ne_one).hom ≫
        (intervalProductIso h).hom ≫ kernel.ι (quotientProductProjection h) ≫
        (doubleXIso₁ (quotientDiagonal U) ComplexShape.up_rel_zero_one zero_ne_one).inv := by
  rw [intervalToDiagonal_def, doubleMap_f₁, Category.assoc]

/-- Enlarging the auxiliary family commutes strictly with the comparison.
Neither diagonal has to be epic. -/
@[reassoc (attr := simp)]
theorem doubleMap_intervalToDiagonal :
    doubleMap ComplexShape.up_rel_zero_one zero_ne_one _ _
        (intervalRestriction_naturality h (h.trans k) le_rfl k) ≫
      intervalToDiagonal (h.trans k) = intervalToDiagonal h := by
  rw [intervalToDiagonal_def, intervalToDiagonal_def, ← doubleMap_comp]
  congr 1
  · simp
  · ext i
    simp

/-- Epimorphy is required only at the auxiliary family. -/
theorem quasiIso_intervalToDiagonal [Epi (quotientDiagonal V)] :
    QuasiIso (intervalToDiagonal h) := by
  have : Epi (quotientProductProjection h) := epi_of_epi_fac (quotientDiagonal_projection h)
  exact quasiIso_doubleMap_of_bicartesianSq _ _ (BicartesianSq.of_isPullback_isPushout
    (isPullback_quotientDiagonal h) ((isPushout_quotientDiagonal_iff h).mpr inferInstance))

end CategoryTheory.Subobject
