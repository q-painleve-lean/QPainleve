/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange

/-! # Base change along a composite direct image -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y S X' Y' S' : Scheme.{u}}
    {i : Y ⟶ X} {f : X ⟶ S} {i' : Y' ⟶ X'} {f' : X' ⟶ S'}
    {p : Y' ⟶ Y} {q : X' ⟶ X} {g : S' ⟶ S}

/-- Vertical pasting for the canonical direct image base change map. -/
@[reassoc]
theorem pushforwardBaseChange_vert_comp (u : CommSq p i' i q) (w : CommSq q f' f g)
    (N : Y.Modules) :
    (pullback g).map ((pushforwardComp i f).hom.app N) ≫
      (pushforwardBaseChange (u.vert_comp w)).app N =
    (pushforwardBaseChange w).app ((pushforward i).obj N) ≫
      (pushforward f').map ((pushforwardBaseChange u).app N) ≫
        (pushforwardComp i' f').hom.app ((pullback p).obj N) := by
  let α : TwoSquare (pullback g) (pullback f) (pullback f') (pullback q) :=
    (pullbackCompIsoOfCommSq w).inv
  let β : TwoSquare (pullback q) (pullback i) (pullback i') (pullback p) :=
    (pullbackCompIsoOfCommSq u).inv
  let δ : TwoSquare (pullback g) (pullback (i ≫ f)) (pullback (i' ≫ f')) (pullback p) :=
    (pullbackCompIsoOfCommSq (u.vert_comp w)).inv
  have he : δ.whiskerLeft (pullbackComp i f).inv =
      (α.vComp β).whiskerRight (pullbackComp i' f').inv := by
    apply NatTrans.ext
    funext M
    apply (cancel_epi ((pullback p).map ((pullbackComp i f).hom.app M) ≫
      (pullbackCompIsoOfCommSq (u.vert_comp w)).hom.app M)).mp
    simp only [TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app, TwoSquare.vComp_app,
      α, β, δ, Category.assoc]
    rw [Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id, pullbackCompIsoOfCommSq_vert_comp_hom_app_assoc u w,
      Iso.hom_inv_id_app_assoc, ← Category.assoc ((pullback i').map _), ← Functor.map_comp,
      Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app]
    rfl
  have h := congrArg (mateEquiv (G := pullback g) (H := pullback p)
    ((pullbackPushforwardAdjunction f).comp (pullbackPushforwardAdjunction i))
    (pullbackPushforwardAdjunction (i' ≫ f'))) he
  rw [conjugateEquiv_mateEquiv_vcomp _ (pullbackPushforwardAdjunction (i ≫ f)),
    mateEquiv_conjugateEquiv_vcomp _
      ((pullbackPushforwardAdjunction f').comp (pullbackPushforwardAdjunction i')), mateEquiv_hcomp,
    conjugateEquiv_pullbackComp_inv, conjugateEquiv_pullbackComp_inv] at h
  rw [pushforwardBaseChange_eq_mate, pushforwardBaseChange_eq_mate, pushforwardBaseChange_eq_mate]
  simpa only [TwoSquare.whiskerTop_app, TwoSquare.whiskerBottom_app, TwoSquare.hComp_app,
    Category.assoc, α, β, δ] using NatTrans.congr_app h N

/-- When base change holds along the first map, base change for the
composite is equivalent to base change along the second on the direct image. -/
theorem isIso_pushforwardBaseChange_app_pushforward_iff
    (u : CommSq p i' i q) (w : CommSq q f' f g) (N : Y.Modules)
    [IsIso ((pushforwardBaseChange u).app N)] :
    IsIso ((pushforwardBaseChange w).app ((pushforward i).obj N)) ↔
      IsIso ((pushforwardBaseChange (u.vert_comp w)).app N) := by
  rw [← isIso_comp_left_iff ((pullback g).map ((pushforwardComp i f).hom.app N))
    ((pushforwardBaseChange (u.vert_comp w)).app N), pushforwardBaseChange_vert_comp u w N,
    isIso_comp_right_iff]

end AlgebraicGeometry.Scheme.Modules
