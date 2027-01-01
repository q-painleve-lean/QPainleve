/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! # Direct images of cokernels recovered by pullback -/

public noncomputable section

open CategoryTheory
open CategoryTheory.Limits hiding pullback
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y S : Scheme.{u}} (j : Y ⟶ X) {M N : X.Modules} (f : M ⟶ N)

local notation "η" => Adjunction.unit (pullbackPushforwardAdjunction j)

/-- If the adjunction unit recovers the cokernel of `f`, its direct image along `p`
is the direct image of the cokernel of the pulled-back map along `j ≫ p`. -/
def pushforwardCokernelPullbackIso (p : X ⟶ S)
    [IsIso ((η).app (cokernel f))] :
    (pushforward p).obj (cokernel f) ≅
      (pushforward (j ≫ p)).obj (cokernel ((pullback j).map f)) := by
  let e := asIso ((η).app (cokernel f)) ≪≫
    (pushforward j).mapIso (PreservesCokernel.iso (pullback j) f)
  exact (pushforward p).mapIso e ≪≫ (pushforwardComp j p).app _

end AlgebraicGeometry.Scheme.Hom
