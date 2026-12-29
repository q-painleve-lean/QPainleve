/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.GlobalSections.OpenImmersion
import TauCeti.AlgebraicGeometry.Modules.Derived.BaseChange

/-! # Excision for derived global sections -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

variable {K : DerivedCategory X.Modules}

universe z

variable {U V : X.Opens} [HasDerivedCategory.{z} U.toScheme.Modules]
    [HasDerivedCategory.{z} V.toScheme.Modules] (hUV : U ⊔ V = ⊤)
    (hU : IsZero (U.ι.derivedRestrict.obj K))

include hUV hU

/-- Excision for derived global sections when the complement misses the support. -/
theorem isIso_derivedGlobalSectionsRestrict_app_of_isZero :
    IsIso ((V.ι.derivedGlobalSectionsRestrict R).app K) := by
  have := Scheme.isIso_derivedRestrictAdjunction_unit_app_of_isZero hUV hU
  rw [Scheme.Hom.derivedGlobalSectionsRestrict_app]
  infer_instance

end AlgebraicGeometry.Scheme.Modules
