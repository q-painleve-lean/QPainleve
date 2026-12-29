/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.BaseChange.Composition

/-! # Base change for a direct image along a section -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S X' S' : Scheme.{u}} {p : S' ⟶ S}

private theorem baseChange_of_eq_id {i : S ⟶ S} {i' : S' ⟶ S'}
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
  refine hom_ext _ _ fun U ↦ ?_
  simp only [Hom.comp_app, NatTrans.comp_app, Iso.trans_hom, pushforward_map_app,
    pushforwardComp_hom_app_app, pushforwardComp_inv_app_app, pushforwardCongr_hom_app_app,
    pushforwardId_hom_app_app, Functor.id_obj, Hom.id_base]
  let N := (pullback p).obj M
  let V := p ⁻¹ᵁ U
  let e := ((pullbackPushforwardAdjunction p).unit.app M).app U
  change (e ≫ 𝟙 _ ≫ N.presheaf.map (𝟙 (Opposite.op V)) ≫ 𝟙 _) ≫
    N.presheaf.map (𝟙 (Opposite.op V)) ≫ 𝟙 _ = (M.presheaf.map (𝟙 (Opposite.op U)) ≫ 𝟙 _) ≫ e
  simp only [Functor.id_obj, Functor.comp_obj, pushforward_obj_obj, Functor.op_obj,
    Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id]
  exact (congrArg (e ≫ ·) (N.presheaf.map_id _)).trans
    ((Category.comp_id e).trans (Category.id_comp e).symm)

/-- Pasting the base change squares of a section and its projection recovers
the pullback of the canonical comparison with the identity. -/
@[reassoc] theorem pushforwardBaseChange_section {f : X ⟶ S} {f' : X' ⟶ S'} {q : X' ⟶ X}
    (s : SplitEpi f) (s' : SplitEpi f') (u : CommSq p s'.section_ s.section_ q)
    (w : CommSq q f' f p) (M : S.Modules) :
    (pushforwardBaseChange w).app ((pushforward s.section_).obj M) ≫
      (pushforward f').map ((pushforwardBaseChange u).app M) ≫
        (f'.pushforwardSectionIso s').hom.app ((pullback p).obj M) =
      (pullback p).map ((f.pushforwardSectionIso s).hom.app M) := by
  have h := baseChange_of_eq_id (u.vert_comp w) s.id s'.id M
  rw [Scheme.Hom.pushforwardSectionIso_hom_app, Scheme.Hom.pushforwardSectionIso_hom_app,
    ← pushforwardBaseChange_vert_comp_assoc, h,
    Functor.map_comp]

end AlgebraicGeometry.Scheme.Modules
