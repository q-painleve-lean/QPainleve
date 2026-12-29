/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import all TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic

/-! # Scalar extension of homogeneous sections on the projective line -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.Limits

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

local notation "𝒜(" T ")" => TauCeti.SymmetricAlgebra.homogeneousSubmodule T (Fin 2 → T)

/-- Scalar extension acts by applying the coefficient map to a homogeneous section. -/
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

end TauCeti.AlgebraicGeometry.projectiveLine
