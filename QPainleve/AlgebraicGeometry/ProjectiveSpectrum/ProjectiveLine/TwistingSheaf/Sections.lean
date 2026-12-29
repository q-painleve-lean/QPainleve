/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import all TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic

/-! # Scalar extension of homogeneous sections on the projective line -/

public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.Limits

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

local notation "𝒜(" T ")" => TauCeti.SymmetricAlgebra.homogeneousSubmodule T (Fin 2 → T)

/-- Scalar extension acts by applying the coefficient map to a homogeneous section. -/
@[simp↓] -- Apply before Opens.map_top changes the pullback section’s type.
theorem pullbackBaseChangeProjectionTwistingSheafIso_hom_app_toTwistingSheaf
    (n : ℕ) (r : 𝒜(R) n) :
    (pullbackBaseChangeProjectionTwistingSheafIso R A n).hom.app ⊤
      ((baseChangeProjection R A).pullbackSections (Proj.twistingSheaf 𝒜(R) n) ⊤
        (Proj.toTwistingSheaf 𝒜(R) rfl ⊤ r)) =
      Proj.toTwistingSheaf 𝒜(A) (rfl : (n : ℤ) = n) ⊤
        ⟨coefficientMap R A r, Graded.map_mem (coefficientMap R A) r.property⟩ := by
  rw [← Scheme.Hom.pullbackSectionsLE_top, pullbackBaseChangeProjectionTwistingSheafIso,
    Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  erw [Scheme.Hom.pullbackSectionsLE_congr, Scheme.Hom.pullbackSectionsLE_top,
    Proj.pullbackTwistingSheafIso_hom]
  exact (Proj.pullbackTwistingSheafMap_app_pullbackSections _ _ n ⊤ _).trans
    (Proj.comap_toTwistingSheaf _ _ Set.Subset.rfl rfl r)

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

end TauCeti.AlgebraicGeometry.projectiveLine
