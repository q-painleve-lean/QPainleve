/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback

/-! # Base change for direct images of invertible sheaves -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.IsPullback

variable {S T X Y : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}
    (H : IsPullback p q f g) [IsAffineHom f]

/-- Pulling a line back along the upper arrow and then projecting gives
the pullback of its direct image, naturally in the line. -/
def pushforwardLineIso :
    (SheafOfModules.isInvertible X).ι ⋙ pushforward f ⋙ pullback g ≅
      InvertibleSheaf.pullback p ⋙ (SheafOfModules.isInvertible Y).ι ⋙ pushforward q := by
  have hi (L : InvertibleSheaf X) : IsIso ((pushforwardBaseChange H.toCommSq).app L.obj) :=
    isIso_pushforwardBaseChange_app_of_isAffineHom H L.obj
  exact NatIso.ofComponents (fun L ↦ @asIso _ _ _ _ _ (hi L))
    (fun a ↦ (pushforwardBaseChange H.toCommSq).naturality a.hom)

@[simp] theorem pushforwardLineIso_hom_app (L : InvertibleSheaf X) :
    H.pushforwardLineIso.hom.app L = (pushforwardBaseChange H.toCommSq).app L.obj := by rfl

@[reassoc (attr := simp)] theorem pushforwardLineIso_inv_app_comp (L : InvertibleSheaf X) :
    H.pushforwardLineIso.inv.app L ≫ (pushforwardBaseChange H.toCommSq).app L.obj = 𝟙 _ := by
  rw [← H.pushforwardLineIso_hom_app L]
  exact H.pushforwardLineIso.inv_hom_id_app _

end CategoryTheory.IsPullback
