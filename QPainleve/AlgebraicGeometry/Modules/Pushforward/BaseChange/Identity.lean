/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange

/-! # Base change along identities -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S S' : Scheme.{u}}

/-- Horizontal identity squares induce the identity comparison, transported
by the canonical identification of pullback along an identity. -/
@[reassoc] theorem pushforwardBaseChange_id (f : X ⟶ S) (M : X.Modules) :
    (pushforwardBaseChange (show CommSq (𝟙 X) f f (𝟙 S) from ⟨by simp⟩)).app M ≫
      (pushforward f).map ((pullbackId X).hom.app M) =
    (pullbackId S).hom.app ((pushforward f).obj M) := by
  apply ((pullbackPushforwardAdjunction (𝟙 S)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
    ← Category.assoc, unit_comp_pushforward_map_pushforwardBaseChange_app,
    ← unit_conjugateEquiv Adjunction.id, conjugateEquiv_pullbackId_hom,
    Adjunction.id_unit, NatTrans.id_app]
  have h := unit_conjugateEquiv Adjunction.id
    (pullbackPushforwardAdjunction (𝟙 X)) (pullbackId X).hom M
  rw [conjugateEquiv_pullbackId_hom, Adjunction.id_unit, NatTrans.id_app, Category.id_comp] at h
  let c := (pushforwardComp (𝟙 X) f).hom ≫
    (pushforwardCongr (show 𝟙 X ≫ f = f ≫ 𝟙 S by simp)).hom ≫ (pushforwardComp f (𝟙 S)).inv
  have hc := c.naturality ((pullbackId X).hom.app M)
  dsimp only [Functor.comp_map] at hc
  rw [Category.assoc, ← hc, ← Functor.map_comp_assoc, ← h]
  refine hom_ext _ _ fun U ↦ ?_
  simp only [c, NatTrans.comp_app, Hom.comp_app, pushforward_map_app,
    pushforwardId_inv_app_app, pushforwardComp_hom_app_app, pushforwardCongr_hom_app_app,
    pushforwardComp_inv_app_app, Functor.id_obj, Category.id_comp]
  exact (Category.id_comp _).trans ((Category.id_comp _).trans
    ((Category.comp_id _).trans (M.presheaf.map_id _)))

private theorem paste_units {C : Type*} [Category* C] {A B D E F : C}
    (a : A ⟶ B) (b : B ⟶ D) (e : E ≅ D) (c : D ⟶ F) (d : B ⟶ F)
    (l : E ⟶ F) (r : A ⟶ F) (hl : e.hom ≫ c = l) (hr : a ≫ d = r)
    (hw : b ≫ c = d) : (a ≫ b ≫ e.inv) ≫ l = r := by
  rw [← hl, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hw, hr]

private theorem pushforward_identity_square {p : S' ⟶ S} (w : CommSq p (𝟙 S') (𝟙 S) p)
    (N : S'.Modules) :
    ((pushforwardComp p (𝟙 S)).hom ≫ (pushforwardCongr w.w).hom ≫
      (pushforwardComp (𝟙 S') p).inv).app N ≫ (pushforward p).map ((pushforwardId S').hom.app N) =
      (pushforwardId S).hom.app ((pushforward p).obj N) := by
  have hc {a b c : S' ⟶ S} (e : a = b) (e' : b = c) :
      pushforwardCongr e ≪≫ pushforwardCongr e' = pushforwardCongr (e.trans e') := by
    subst b c
    simp
  have hl := congrArg (fun e ↦ e.hom.app N) (pushforward_id_comp p)
  have hr := congrArg (fun e ↦ e.hom.app N) (pushforward_comp_id p)
  have hw := congrArg (fun e ↦ e.hom.app N) (hc w.w (Category.id_comp p))
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_hom_app] at hl hr hw
  have hl := hl.trans (Category.comp_id _)
  have hr := hr.trans (Category.comp_id _)
  exact paste_units ((pushforwardComp p (𝟙 S)).hom.app N) ((pushforwardCongr w.w).hom.app N)
    ((pushforwardComp (𝟙 S') p).app N) ((pushforwardCongr (Category.id_comp p)).hom.app N)
    ((pushforwardCongr (Category.comp_id p)).hom.app N) _ _ hl hr hw

/-- A square with identity vertical arrows induces the identity on the
pullback after transport along the given equalities. -/
@[reassoc] theorem pushforwardBaseChange_of_eq_id {p : S' ⟶ S} {i : S ⟶ S} {i' : S' ⟶ S'}
    (w : CommSq p i' i p) (h : i = 𝟙 S) (h' : i' = 𝟙 S') (M : S.Modules) :
    (pushforwardBaseChange w).app M ≫
        (pushforwardCongr h' ≪≫ pushforwardId S').hom.app ((pullback p).obj M) =
      (pullback p).map ((pushforwardCongr h ≪≫ pushforwardId S).hom.app M) := by
  subst i i'
  apply ((pullbackPushforwardAdjunction p).homEquiv
    ((pushforward (𝟙 S)).obj M) ((pullback p).obj M)).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
    ← Category.assoc, unit_comp_pushforward_map_pushforwardBaseChange_app]
  have hn := (pullbackPushforwardAdjunction p).unit.naturality
    ((pushforwardCongr (rfl : 𝟙 S = 𝟙 S) ≪≫ pushforwardId S).hom.app M)
  dsimp only [Functor.comp_map, Functor.id_map] at hn
  rw [← hn]
  simp only [Iso.trans_hom, pushforwardCongr_refl, Iso.refl_hom,
    Category.id_comp]
  erw [Category.assoc, pushforward_identity_square w, (pushforwardId S).hom.naturality]

end AlgebraicGeometry.Scheme.Modules
