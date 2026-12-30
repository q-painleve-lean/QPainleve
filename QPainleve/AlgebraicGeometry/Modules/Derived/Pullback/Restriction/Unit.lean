/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Adjunction
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict
import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Derived.BaseChange
import QPainleve.CategoryTheory.Adjunction.Restriction

/-! # Restriction of the derived pullback unit to open subschemes -/

public section

open CategoryTheory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v w v' w'
namespace AlgebraicGeometry.Scheme.Hom
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
variable (U : Y.Opens) [HasDerivedCategory.{v'} (f ⁻¹ᵁ U).toScheme.Modules]
    [HasDerivedCategory.{w'} U.toScheme.Modules]

/-- The restriction of the unit is invertible exactly when the unit of the restricted
map is invertible at the restricted object. -/
theorem isIso_derivedRestrict_map_derivedPullbackTotalDirectImageAdjunction_unit_app_iff
    (K : DerivedCategory Y.Modules) :
    IsIso (U.ι.derivedRestrict.map (f.derivedPullbackTotalDirectImageAdjunction.unit.app K)) ↔
      IsIso ((f ∣_ U).derivedPullbackTotalDirectImageAdjunction.unit.app
        (U.ι.derivedRestrict.obj K)) :=
  f.derivedPullbackTotalDirectImageAdjunction.isIso_map_unit_app_iff_of_comp
    (f ∣_ U).derivedPullbackTotalDirectImageAdjunction
    U.ι.derivedRestrictAdjunction (f ⁻¹ᵁ U).ι.derivedRestrictAdjunction
    (CommSq.derivedPullbackCompDerivedRestrictIso (CommSq.mk (morphismRestrict_ι f U)).flip)
    (f.restrictTotalDirectImageIso U) K

end AlgebraicGeometry.Scheme.Hom
