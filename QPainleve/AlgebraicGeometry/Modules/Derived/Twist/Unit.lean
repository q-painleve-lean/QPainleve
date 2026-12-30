/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Twist.Section
public import QPainleve.AlgebraicGeometry.Modules.Restriction.Derived.Unit
import QPainleve.AlgebraicGeometry.Modules.Restriction.Section

/-! # The derived restriction unit on the nonvanishing locus of a section -/

public section

open CategoryTheory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent
open TauCeti.AlgebraicGeometry

universe u v v'

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
  (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))

local notation "U" => (L.obj.nonvanishingLocus s)

/-- Invertibility of a line bundle section on a quasi-coherent complex identifies
it with the derived direct image of its restriction to the nonvanishing locus. -/
theorem isIso_derivedRestrictAdjunction_unit_app_of_isIso_derivedTensorWithSection
    [HasDerivedCategory.{v'} (U).toScheme.Modules]
    {K : DerivedCategory X.Modules} (hK : DQCoh X K)
    (hs : IsIso ((derivedTensorWithSection L.obj s).app K)) :
    IsIso ((U).ι.derivedRestrictAdjunction.unit.app K) := by
  refine ((U).ι.isIso_derivedRestrictAdjunction_unit_app_iff
    (DQCoh.restrict _ hK)).mpr fun n ↦ ?_
  have := DQCoh.mem_iff.mp hK n
  have := (isIso_derivedTensorWithSection_app_iff L.obj s K).mp hs n
  exact isIso_restrictAdjunction_unit_app_of_isIso_tensorWithSection _ s

end AlgebraicGeometry.Scheme.Modules
