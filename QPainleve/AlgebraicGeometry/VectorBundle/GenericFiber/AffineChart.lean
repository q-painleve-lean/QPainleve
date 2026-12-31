/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Scheme.AffineChart.Germ
public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber.Basic
import QPainleve.Algebra.Module.LocalizedModule.Span
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower

/-! # Localizing sections on an affine chart at the generic point -/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] (E : FiniteLocallyFreeSheaf X)
    {A : Type u} [CommRing A] (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    [Nonempty (j ''ᵁ ⊤)]

/-- The generic value of a section is linear over the coordinates of the chart. -/
def chartSectionsToGenericFiber :
    letI := Module.compHom Γ(E.obj, j ''ᵁ ⊤) j.chartRingEquiv.toRingHom
    letI := Module.compHom ((genericFiber X).obj E).obj j.chartToFunctionField
    Γ(E.obj, j ''ᵁ ⊤) →ₗ[A] ((genericFiber X).obj E).obj :=
  letI := Module.compHom Γ(E.obj, j ''ᵁ ⊤) j.chartRingEquiv.toRingHom
  letI := Module.compHom ((genericFiber X).obj E).obj j.chartToFunctionField
  letI := j.chartRingEquiv.toRingHom.toAlgebra
  letI := j.chartToFunctionField.toAlgebra
  haveI := IsScalarTower.of_compHom A Γ(X, j ''ᵁ ⊤) Γ(E.obj, j ''ᵁ ⊤)
  haveI := IsScalarTower.of_compHom A X.functionField ((genericFiber X).obj E).obj
  (E.sectionsToGenericFiber (j ''ᵁ ⊤)).restrictScalarsₛₗ
    (τ := RingHom.id A) (fun a ↦ (j.chartToFunctionField_apply a).symm)

@[simp] theorem chartSectionsToGenericFiber_apply (x : Γ(E.obj, j ''ᵁ ⊤)) :
    E.chartSectionsToGenericFiber j x = E.sectionsToGenericFiber (j ''ᵁ ⊤) x := by
  unfold chartSectionsToGenericFiber
  let := j.chartRingEquiv.toRingHom.toAlgebra
  let := Module.compHom Γ(E.obj, j ''ᵁ ⊤) j.chartRingEquiv.toRingHom
  have := IsScalarTower.of_compHom A Γ(X, j ''ᵁ ⊤) Γ(E.obj, j ''ᵁ ⊤)
  let := j.chartToFunctionField.toAlgebra
  let := Module.compHom ((genericFiber X).obj E).obj j.chartToFunctionField
  have := IsScalarTower.of_compHom A X.functionField ((genericFiber X).obj E).obj
  apply LinearMap.restrictScalarsₛₗ_apply

@[simp] theorem coe_chartSectionsToGenericFiber :
    ⇑(E.chartSectionsToGenericFiber j) = ⇑(E.sectionsToGenericFiber (j ''ᵁ ⊤)) :=
  funext (E.chartSectionsToGenericFiber_apply j)

/-- The sections on an affine chart localize to the generic fiber even
when the chart ring and the ring of sections are not definitionally equal. -/
theorem isLocalizedModule_chartSectionsToGenericFiber :
    letI := Module.compHom Γ(E.obj, j ''ᵁ ⊤) j.chartRingEquiv.toRingHom
    letI := Module.compHom ((genericFiber X).obj E).obj j.chartToFunctionField
    IsLocalizedModule A⁰ (E.chartSectionsToGenericFiber j) := by
  let := j.chartToFunctionField.toAlgebra
  have := j.isFractionRing_chartToFunctionField
  let := Module.compHom Γ(E.obj, j ''ᵁ ⊤) j.chartRingEquiv.toRingHom
  let := Module.compHom ((genericFiber X).obj E).obj j.chartToFunctionField
  have := IsScalarTower.of_compHom A X.functionField ((genericFiber X).obj E).obj
  apply (LinearMap.isLocalizedModule_iff_span_range_eq_top (A := X.functionField) A⁰ _
    (by rw [coe_chartSectionsToGenericFiber]; exact E.sectionsToGenericFiber_injective _)).mpr
  rw [coe_chartSectionsToGenericFiber]
  exact E.span_range_sectionsToGenericFiber_eq_top (j ''ᵁ ⊤)
    ((isAffineOpen_top _).image_of_isOpenImmersion j)

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
