/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Sections
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.LinearMatrix
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Sections

/-! # The standard isomorphism for pulling back the twisting line and its linear sections -/

public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.Limits

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- Scalar extension on the degree-one line in the invertible-sheaf model. -/
def pullbackTwistingLineBundleOneIso :
    (pullback (baseChangeProjection R A)).obj (twistingLineBundleOne R).obj ≅
      (twistingLineBundleOne A).obj :=
  (pullback (baseChangeProjection R A)).mapIso (eqToIso (twistingLineBundleOne_obj R)) ≪≫
    pullbackBaseChangeProjectionTwistingSheafIso R A 1 ≪≫
    (eqToIso (twistingLineBundleOne_obj A)).symm

@[reassoc]
theorem pullbackTwistingLineBundleOneIso_hom :
    (pullbackTwistingLineBundleOneIso R A).hom =
      (pullback (baseChangeProjection R A)).map (eqToHom (twistingLineBundleOne_obj R)) ≫
        (pullbackBaseChangeProjectionTwistingSheafIso R A 1).hom ≫
        eqToHom (twistingLineBundleOne_obj A).symm := by
  rw [pullbackTwistingLineBundleOneIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, eqToIso.hom, eqToIso.inv]

@[reassoc]
theorem pullbackTwistingLineBundleOneIso_inv :
    (pullbackTwistingLineBundleOneIso R A).inv =
      eqToHom (twistingLineBundleOne_obj A) ≫
        (pullbackBaseChangeProjectionTwistingSheafIso R A 1).inv ≫
        (pullback (baseChangeProjection R A)).map (eqToHom (twistingLineBundleOne_obj R).symm) := by
  rw [pullbackTwistingLineBundleOneIso, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv,
    Functor.mapIso_inv, eqToIso.hom, eqToIso.inv, Category.assoc]

/-- The pullback of a linear section has the two scalar-extended coefficients. -/
theorem pullbackTwistingLineBundleOneIso_hom_app_linearSectionEquiv (v : Fin 2 → R) :
    (pullbackTwistingLineBundleOneIso R A).hom.app ⊤
        ((baseChangeProjection R A).pullbackSections (twistingLineBundleOne R).obj ⊤
          (linearSectionEquiv R v)) =
      linearSectionEquiv A (fun i ↦ algebraMap R A (v i)) := by
  apply Scheme.Hom.app_pullbackSections_of_iso _ (eqToIso (twistingLineBundleOne_obj R))
    (eqToIso (twistingLineBundleOne_obj A)) (pullbackBaseChangeProjectionTwistingSheafIso R A 1)
  rw [eqToIso.hom, eqToIso.hom, linearSectionEquiv_toTwistingSheaf,
    linearSectionEquiv_toTwistingSheaf]
  refine (pullbackBaseChangeProjectionTwistingSheafIso_hom_app_toTwistingSheaf
    R A 1 _).trans ?_
  congr 1
  apply Subtype.ext
  exact (congrArg (coefficientMap R A)
    (TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleOneEquiv_symm_apply R _ _)).trans
      ((coefficientMap_ι R A v).trans
        (TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleOneEquiv_symm_apply A _ _).symm)

end TauCeti.AlgebraicGeometry.projectiveLine
