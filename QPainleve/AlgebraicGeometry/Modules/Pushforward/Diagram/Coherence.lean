/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Diagram
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.BaseChange.Identity

/-! # Compatibility of direct image with the pullback constraints -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {J : Type*} [Category* J] {X Y : J ⥤ Scheme.{u}} (p : X ⟶ Y)
    {i j k : LocallyDiscrete Jᵒᵖ}

/-- Direct image commutes with the identity constraint on the diagram. -/
@[reassoc] theorem diagramBaseChange_id (i : LocallyDiscrete Jᵒᵖ) (M : (X.obj i.as.unop).Modules) :
    (pushforwardBaseChange ⟨p.naturality (𝟙 i.as.unop)⟩).app M ≫
      (pushforward (p.app i.as.unop)).map (((overDiagram X).mapId i).hom.toNatTrans.app M) =
    ((overDiagram Y).mapId i).hom.toNatTrans.app ((pushforward (p.app i.as.unop)).obj M) := by
  have hid (Z : J ⥤ Scheme.{u}) (N : (Z.obj i.as.unop).Modules) :
      ((overDiagram Z).mapId i).hom.toNatTrans.app N =
        (pullbackCongr (Z.map_id i.as.unop)).hom.app N ≫ (pullbackId _).hom.app N :=
    overDiagram_mapId_hom_app Z N
  rw [hid X, hid Y,
    (pushforward (p.app i.as.unop)).map_comp, ← Category.assoc,
    ← pushforwardBaseChange_congr _ ⟨by simp⟩ (Y.map_id _) (X.map_id _),
    Category.assoc, pushforwardBaseChange_id]

private theorem comp_aux {i j k : J} (a : j ⟶ i) (b : k ⟶ j) (M : (X.obj i).Modules) :
    (pushforwardBaseChange ⟨p.naturality (b ≫ a)⟩).app M ≫
        (pushforward (p.app k)).map ((pullbackCongr (X.map_comp b a)).hom.app M ≫
          (pullbackComp (X.map b) (X.map a)).inv.app M) =
      ((pullbackCongr (Y.map_comp b a)).hom.app _ ≫
        (pullbackComp (Y.map b) (Y.map a)).inv.app ((pushforward (p.app i)).obj M)) ≫
        (pullback (Y.map b)).map ((pushforwardBaseChange ⟨p.naturality a⟩).app M) ≫
          (pushforwardBaseChange ⟨p.naturality b⟩).app ((pullback (X.map a)).obj M) := by
  let w : CommSq _ _ _ _ := ⟨p.naturality a⟩
  let v : CommSq _ _ _ _ := ⟨p.naturality b⟩
  rw [(pushforward (p.app k)).map_comp, ← Category.assoc,
    ← pushforwardBaseChange_congr _ (v.horiz_comp w)
      (Y.map_comp _ _) (X.map_comp _ _), pushforwardBaseChange_horiz_comp w v]
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
    Functor.comp_obj]
  erw [(pushforward (p.app k)).map_id, Category.comp_id]

/-- Pulling a direct image back along two arrows successively and along
their composite gives the same comparison after pullback associativity. -/
@[reassoc] theorem diagramBaseChange_comp (a : i ⟶ j) (b : j ⟶ k) (M : (X.obj i.as.unop).Modules) :
    (pushforwardBaseChange ⟨p.naturality (b.as.unop ≫ a.as.unop)⟩).app M ≫
        (pushforward (p.app k.as.unop)).map
          (((overDiagram X).mapComp a b).hom.toNatTrans.app M) =
      ((overDiagram Y).mapComp a b).hom.toNatTrans.app ((pushforward (p.app i.as.unop)).obj M) ≫
        (pullback (Y.map b.as.unop)).map ((pushforwardBaseChange ⟨p.naturality a.as.unop⟩).app M) ≫
          (pushforwardBaseChange ⟨p.naturality b.as.unop⟩).app
            ((pullback (X.map a.as.unop)).obj M) := by
  rw [← show a.as.unop.op.toLoc = a from rfl, ← show b.as.unop.op.toLoc = b from rfl]
  rw [overDiagram_mapComp_hom_app, overDiagram_mapComp_hom_app]
  exact comp_aux p a.as.unop b.as.unop M

end AlgebraicGeometry.Scheme.Modules
