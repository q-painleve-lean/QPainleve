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

variable {X S : Scheme.{u}}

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

end AlgebraicGeometry.Scheme.Modules
