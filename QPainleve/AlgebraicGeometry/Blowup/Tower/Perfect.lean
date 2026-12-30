/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.IsoLocus.Regular
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Proper

/-! # Perfect direct images along towers of blowups at regular points -/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory

universe u v w

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}
    [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{v} Y.Modules]

/-- The projection of a tower of blowups at regular closed points over a locally
Noetherian scheme sends perfect complexes to perfect complexes. -/
theorem isPerfect_totalDirectImage_toBase (hT : IsRegularPointTower X T)
    {K : DerivedCategory Y.Modules} (hK : isPerfect Y K) :
    isPerfect X (T.toBase.totalDirectImage.obj K) :=
  T.toBase.isPerfect_totalDirectImage_of_isProper_of_isRegularLocalRing
    (fun _ hx ↦ hT.isRegularLocalRing_stalk_of_mem_centre hx) hK

end TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower
