/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Restriction
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Unit
import TauCeti.AlgebraicGeometry.Modules.Derived.BaseChange
import QPainleve.CategoryTheory.Adjunction.Restriction

/-! # Restricting the derived pullback unit -/

public section

open CategoryTheory DerivedCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v w v' w'

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] (f : X ⟶ Y)
    (U : Y.Opens) [HasDerivedCategory.{v'} (f ⁻¹ᵁ U).toScheme.Modules]
    [HasDerivedCategory.{w'} U.toScheme.Modules]

/-- The restriction of the unit is invertible exactly when the unit of the restricted
map is invertible at the restricted object. -/
theorem isIso_derivedRestrict_map_derivedPullbackAdj_unit_app_iff
    (K : DerivedCategory Y.Modules) :
    IsIso (U.ι.derivedRestrict.map (f.derivedPullbackAdj.unit.app K)) ↔
      IsIso ((f ∣_ U).derivedPullbackAdj.unit.app (U.ι.derivedRestrict.obj K)) :=
  f.derivedPullbackAdj.isIso_map_unit_app_iff_of_comp (f ∣_ U).derivedPullbackAdj
    U.ι.derivedRestrictAdjunction (f ⁻¹ᵁ U).ι.derivedRestrictAdjunction
    (CommSq.derivedPullbackCompDerivedRestrictIso (CommSq.mk (morphismRestrict_ι f U)).flip)
    (f.restrictTotalDirectImageIso U) K

end AlgebraicGeometry.Scheme.Hom
