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

/-- The forward map pushes forward the unit followed by the cokernel comparison. -/
@[reassoc]
lemma pushforwardCokernelPullbackIso_hom (p : X ⟶ S)
    [IsIso ((η).app (cokernel f))] :
    (j.pushforwardCokernelPullbackIso f p).hom =
      (pushforward p).map ((η).app (cokernel f) ≫
        (pushforward j).map (PreservesCokernel.iso (pullback j) f).hom) ≫
      (pushforwardComp j p).hom.app (cokernel ((pullback j).map f)) := by rfl

/-- The inverse map undoes the cokernel comparison and then the adjunction unit. -/
@[reassoc]
lemma pushforwardCokernelPullbackIso_inv (p : X ⟶ S)
    [IsIso ((η).app (cokernel f))] :
    (j.pushforwardCokernelPullbackIso f p).inv =
      (pushforwardComp j p).inv.app (cokernel ((pullback j).map f)) ≫
      (pushforward p).map ((pushforward j).map (PreservesCokernel.iso (pullback j) f).inv ≫
        inv ((η).app (cokernel f))) := by rfl

end AlgebraicGeometry.Scheme.Hom
