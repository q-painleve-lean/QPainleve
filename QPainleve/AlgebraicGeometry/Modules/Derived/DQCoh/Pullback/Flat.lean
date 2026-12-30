/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.DQCoh.Pullback.Basic
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Flat

/-! # Flat pullback preserves complexes with quasi-coherent cohomology -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry

universe u v w

namespace TauCeti.AlgebraicGeometry.Coherent.DQCoh

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    {K : DerivedCategory X.Modules}

/-- Pullback along a flat map preserves quasi-coherence of cohomology in every degree. -/
theorem mapDerivedCategory_pullback (hK : DQCoh X K) (f : Y ⟶ X) [Flat f] :
    DQCoh Y ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) :=
  (DQCoh Y).prop_of_iso (f.derivedPullbackIsoOfFlat.app K) (f.derivedPullback_mem_DQCoh hK)

end TauCeti.AlgebraicGeometry.Coherent.DQCoh
