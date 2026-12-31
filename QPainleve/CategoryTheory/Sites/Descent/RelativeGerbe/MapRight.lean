/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import all TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv

/-! # Relative gerbes after changing the parameter space

For a triangle `G' ⟶ G ⟶ H` commuting up to isomorphism, the map
`F ×[H] G' ⟶ F ×[H] G` inherits local lifting of objects and of isomorphisms.
Neither the map `F ⟶ H` nor the fibres of the four pseudofunctors need satisfy
a descent or a thinness condition.
-/

public section

open CategoryTheory Opposite Bicategory Limits
open CategoryTheory.Pseudofunctor.StrongTrans

universe u v w z

namespace TauCeti.Stack.twoFiberProduct

variable {C : Type u} [Category.{v} C]
    {F G G' H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, max z w}}
    (α : F ⟶ H) {β' : G' ⟶ H} {β : G ⟶ H} (κ : G' ⟶ G) (e : β' ≅ κ ≫ β)
    {J : GrothendieckTopology C}

/-- Changing the right factor by a locally essentially surjective map gives
a locally essentially surjective comparison of 2-fibre products. -/
theorem isLocallyEssSurj_mapRight [κ.IsLocallyEssSurj J] :
    (mapRight α κ e).IsLocallyEssSurj J where
  exists_covering_lift {U} x := by
    change Fiber α β (op U) at x
    obtain ⟨R, hR, h⟩ := IsLocallyEssSurj.exists_covering_lift (η := κ) (J := J) x.snd
    refine ⟨R, hR, fun V f hf ↦ ?_⟩
    obtain ⟨y, ⟨i⟩⟩ := h f hf
    let a := LocallyDiscrete.mk (op V)
    let E : (β'.app a).toFunctor ≅ (κ.app a).toFunctor ⋙ (β.app a).toFunctor :=
      Cat.Hom.toNatIso (isoApp e a)
    let X := (map α β f.op).obj x
    change (κ.app a).toFunctor.obj y ≅ X.snd at i
    let Y : Fiber α β' (op V) :=
      ⟨X.fst, y, X.iso ≪≫ (β.app a).toFunctor.mapIso i.symm ≪≫ (E.app y).symm⟩
    refine ⟨Y, ⟨CategoricalPullback.mkIso (Iso.refl _) i ?_⟩⟩
    change (α.app a).toFunctor.map (𝟙 X.fst) ≫ X.iso.hom =
      ((mapRightSquareIso α κ e).hom.as.app a).toNatTrans.app Y ≫
        (β.app a).toFunctor.map i.hom
    erw [mapRightSquareIso_hom_app α κ e a Y, ← isoApp_hom e a]
    change _ = (Y.iso.hom ≫ (E.app y).hom) ≫ (β.app a).toFunctor.map i.hom
    simp only [Y, CategoryTheory.Functor.map_id, Category.id_comp, Iso.trans_hom,
      Iso.symm_hom, Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_map]
    erw [Category.comp_id]

local notation "K" => mapRight α κ e

-- The compatibility of the lifted pair follows by cancelling the triangle
-- isomorphism in the compatibility equation for its image.
private theorem liftRightIso {a : LocallyDiscrete Cᵒᵖ} {X Y : Fiber α β' a.as}
    (b : ((K).app a).toFunctor.obj X ≅ ((K).app a).toFunctor.obj Y)
    (i : X.snd ≅ Y.snd) (hi : (κ.app a).toFunctor.map i.hom = b.hom.snd) :
    ∃ p : X ≅ Y, ((K).app a).toFunctor.map p.hom = b.hom := by
  let E : (β'.app a).toFunctor ≅ (κ.app a).toFunctor ⋙ (β.app a).toFunctor :=
    Cat.Hom.toNatIso (isoApp e a)
  let c := ((fst α β).app a).toFunctor.mapIso b
  refine ⟨CategoricalPullback.mkIso c i ?_, CategoricalPullback.hom_ext rfl hi⟩
  have hn : (β'.app a).toFunctor.map i.hom ≫ E.hom.app Y.snd =
      E.hom.app X.snd ≫ (β.app a).toFunctor.map ((κ.app a).toFunctor.map i.hom) :=
    E.hom.naturality i.hom
  have hw := b.hom.w
  change (α.app a).toFunctor.map c.hom ≫
      ((mapRightSquareIso α κ e).hom.as.app a).toNatTrans.app Y =
    ((mapRightSquareIso α κ e).hom.as.app a).toNatTrans.app X ≫
      (β.app a).toFunctor.map b.hom.snd at hw
  erw [mapRightSquareIso_hom_app α κ e a Y, mapRightSquareIso_hom_app α κ e a X,
    ← isoApp_hom e a] at hw
  erw [← cancel_mono (E.hom.app Y.snd), Category.assoc, Category.assoc, hn, hi]
  exact hw.trans (Category.assoc _ _ _)

/-- A relative gerbe over a parameter space remains a relative gerbe
after any change of parameters by a 2-fibre product. -/
theorem isRelativeGerbe_mapRight [κ.IsRelativeGerbe J] :
    (K).IsRelativeGerbe J where
  toIsLocallyEssSurj := isLocallyEssSurj_mapRight α κ e
  exists_covering_liftIso {U} X Y b := by
    let j := ((snd α β).app (.mk (op U))).toFunctor.mapIso b
    obtain ⟨R, hR, h⟩ := IsRelativeGerbe.exists_covering_liftIso (η := κ) (J := J)
      (x := X.snd) (x' := Y.snd) j
    refine ⟨R, hR, fun V f hf ↦ ?_⟩
    obtain ⟨i, hi⟩ := h f hf
    let c := (Cat.Hom.toNatIso ((K).naturality f.op.toLoc)).app X ≪≫
      ((twoFiberProduct α β).map f.op.toLoc).toFunctor.mapIso b ≪≫
      ((Cat.Hom.toNatIso ((K).naturality f.op.toLoc)).app Y).symm
    refine liftRightIso α κ e (a := .mk (op V)) c i ?_
    refine hi.trans ?_
    -- The second projection has identity naturality components.
    change _ = ((snd α β' ≫ κ).naturality f.op.toLoc).hom.toNatTrans.app X ≫
      (G.map f.op.toLoc).toFunctor.map j.hom ≫
      ((snd α β' ≫ κ).naturality f.op.toLoc).inv.toNatTrans.app Y
    simp only [comp_naturality_hom_app, comp_naturality_inv_app]
    change _ = ((κ.app _).toFunctor.map (𝟙 _) ≫
      (κ.naturality f.op.toLoc).hom.toNatTrans.app X.snd) ≫
      (G.map f.op.toLoc).toFunctor.map j.hom ≫
      (κ.naturality f.op.toLoc).inv.toNatTrans.app Y.snd ≫ (κ.app _).toFunctor.map (𝟙 _)
    simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, CategoryTheory.Functor.map_id,
      Category.id_comp]
    erw [Category.comp_id]
    rfl

end TauCeti.Stack.twoFiberProduct
