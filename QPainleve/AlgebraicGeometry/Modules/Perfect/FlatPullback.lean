/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Flat
import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Preservation

/-! # Flat pullback preserves perfect complexes -/

public section

open CategoryTheory DerivedCategory

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]

variable [HasDerivedCategory.{w} Y.Modules] {K : DerivedCategory X.Modules}

/-- For a flat morphism, the exact pullback on the derived category preserves perfect
complexes by comparison with derived pullback. -/
theorem isPerfect_mapDerivedCategory_pullback
    (hK : isPerfect X K) (f : Y ⟶ X) [Flat f] :
    isPerfect Y ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) :=
  (isPerfect Y).prop_of_iso (f.derivedPullbackIsoOfFlat.app K)
    (f.isPerfect_le_inverseImage_derivedPullback K hK)

end AlgebraicGeometry.Scheme.Modules
