/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Sections
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.LinearMatrix
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Sections

/-! # Pullback of linear sections of the twisting line -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.Limits

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The pullback of a linear section has the two scalar-extended coefficients. -/
@[simp↓] -- Apply before Opens.map_top changes the pullback section’s type.
theorem pullbackTwistingLineBundleOneIso_hom_app_linearSectionEquiv (v : Fin 2 → R) :
    (pullbackTwistingLineBundleOneIso R A).hom.app ⊤
        ((baseChangeProjection R A).pullbackSections (twistingLineBundleOne R).obj ⊤
          (linearSectionEquiv R v)) =
      linearSectionEquiv A (fun i ↦ algebraMap R A (v i)) := by
  rw [pullbackTwistingLineBundleOneIso_hom]
  apply Scheme.Hom.app_pullbackSections_of_iso _ ⊤ (eqToHom (twistingLineBundleOne_obj R))
    (eqToIso (twistingLineBundleOne_obj A)) (pullbackBaseChangeProjectionTwistingSheafIso R A 1).hom
  erw [eqToIso.hom, linearSectionEquiv_toTwistingSheaf R, linearSectionEquiv_toTwistingSheaf A]
  refine (pullbackBaseChangeProjectionTwistingSheafIso_hom_app_toTwistingSheaf
    R A 1 _).trans ?_
  congr 1
  apply Subtype.ext
  exact (congrArg (coefficientMap R A)
    (TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleOneEquiv_symm_apply R _ _)).trans
      ((coefficientMap_ι R A v).trans
        (TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleOneEquiv_symm_apply A _ _).symm)

end TauCeti.AlgebraicGeometry.projectiveLine
