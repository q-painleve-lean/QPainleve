/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Scheme.AffineChart.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant.AffineChart

/-! # The function field as the fraction field of a chart -/

public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]
    [IrreducibleSpace X] (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    [Nonempty (j ''ᵁ ⊤)]

/-- A chart coordinate viewed as a rational function. -/
def chartToFunctionField : A →+* X.functionField :=
  (X.germToFunctionField (j ''ᵁ ⊤)).hom.comp j.chartRingEquiv.toRingHom

theorem chartToFunctionField_apply (a : A) :
    j.chartToFunctionField a = X.germToFunctionField (j ''ᵁ ⊤) (j.chartRingEquiv a) := by
  rw [chartToFunctionField]
  rfl

variable [IrreducibleSpace Y] (i : Spec (.of B) ⟶ Y) [IsOpenImmersion i]
    [Nonempty (i ''ᵁ ⊤)]

/-- On chart coordinates a dominant pullback is computed by the same ring map. -/
theorem functionFieldMap_chartToFunctionField (f : X ⟶ Y) [IsDominant f] {φ : B →+* A}
    (h : j ≫ f = Spec.map (CommRingCat.ofHom φ) ≫ i) (b : B) :
    f.functionFieldMap (i.chartToFunctionField b) = j.chartToFunctionField (φ b) := by
  rw [chartToFunctionField_apply, chartToFunctionField_apply, chartRingEquiv_apply,
    chartRingEquiv_apply]
  exact f.functionFieldMap_germToFunctionField_of_comp_eq j i _ h b

variable {Z : Scheme.{u}} [IsIntegral Z] (k : Spec (.of A) ⟶ Z) [IsOpenImmersion k]
    [Nonempty (k ''ᵁ ⊤)]

/-- The canonical chart map exhibits the function field as a fraction ring. -/
theorem isFractionRing_chartToFunctionField :
    letI := k.chartToFunctionField.toAlgebra
    IsFractionRing A Z.functionField := by
  unfold chartToFunctionField
  exact (IsFractionRing.isFractionRing_iff_of_base_ringEquiv Z.functionField
    k.chartRingEquiv.symm).mp (functionField_isFractionRing_of_isAffineOpen Z _
      ((isAffineOpen_top _).image_of_isOpenImmersion k))

end AlgebraicGeometry.Scheme.Hom
