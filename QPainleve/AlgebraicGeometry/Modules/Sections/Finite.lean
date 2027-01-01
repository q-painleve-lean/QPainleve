/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-! # Finiteness and finite presentation of global sections from direct images -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Global sections are finite over the base ring if the direct image on the
affine base is quasi-coherent of finite type. -/
theorem finite_globalSections_of_isFiniteType_pushforward (R : Type u) [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] (M : X.Modules)
    [((pushforward (X ↘ Spec (.of R))).obj M).IsQuasicoherent]
    [((pushforward (X ↘ Spec (.of R))).obj M).IsFiniteType] :
    Module.Finite R Γ(M, ⊤) := by
  let p := X ↘ Spec (.of R)
  let N := (pushforward p).obj M
  have := N.finite_moduleSpecΓ
  exact Module.Finite.equiv (N.globalSectionsModuleSpecΓLinearEquiv.symm ≪≫ₗ
    pushforwardGlobalSectionsBaseLinearEquiv R p M)

/-- Finite presentation of the direct image on the affine base gives finite
presentation of global sections over its coordinate ring. -/
theorem finitePresentation_globalSections_of_isFinitePresentation_pushforward
    (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] (M : X.Modules)
    [((pushforward (X ↘ Spec (.of R))).obj M).IsFinitePresentation] :
    Module.FinitePresentation R Γ(M, ⊤) := by
  let p := X ↘ Spec (.of R)
  let N := (pushforward p).obj M
  have := N.finitePresentation_moduleSpecΓ
  exact Module.FinitePresentation.of_equiv (N.globalSectionsModuleSpecΓLinearEquiv.symm ≪≫ₗ
    pushforwardGlobalSectionsBaseLinearEquiv R p M)

end AlgebraicGeometry.Scheme.Modules
