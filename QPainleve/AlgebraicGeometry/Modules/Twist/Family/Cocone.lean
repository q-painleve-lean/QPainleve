/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Twist.Family.Basic
public import QPainleve.AlgebraicGeometry.Modules.Pullback.Triangle

/-!
# Varying the base of a fixed family of weight spaces
-/

public noncomputable section

open CategoryTheory Limits TauCeti

universe u

namespace AlgebraicGeometry.Scheme.Modules.WeightDiagram

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}} (p : Cocone S)
    {M : Type} [AddMonoid M] (L : Discrete M ⥤ p.pt.Modules) [L.LaxMonoidal]

/-- Pull a family of weights back along all legs of a cocone. The change of
weights is induced by the commuting triangle of maps to the vertex. -/
@[expose] def ofCocone : WeightDiagram S M where
  weight X := L ⋙ pullback (p.ι.app X)
  map {X Y} f := Functor.whiskerLeft L
    ((pullbackCongr (p.w f)).inv ≫ (pullbackComp (S.map f) (p.ι.app Y)).inv) ≫
      (Functor.associator _ _ _).inv
  monoidal _ := by infer_instance
  map_id X m := by
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
      Category.comp_id]
    exact pullbackTriangle_id (S.map_id X) (p.w (𝟙 X)) _
  map_comp f g m := by
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
      Category.comp_id]
    exact pullbackTriangle_comp (S.map_comp f g).symm (p.w f) (p.w g) (p.w (f ≫ g)) _

@[simp] theorem ofCocone_weight (X : C) :
    (ofCocone p L).weight X = L ⋙ pullback (p.ι.app X) := rfl

instance {X Y : C} (f : X ⟶ Y) : IsIso ((ofCocone p L).map f) := by
  unfold ofCocone
  dsimp only
  infer_instance

@[simp] theorem ofCocone_map_app {X Y : C} (f : X ⟶ Y) (m : Discrete M) :
    ((ofCocone p L).map f).app m =
      (pullbackCongr (p.w f)).inv.app (L.obj m) ≫
        (pullbackComp (S.map f) (p.ι.app Y)).inv.app (L.obj m) :=
  Category.comp_id _

end AlgebraicGeometry.Scheme.Modules.WeightDiagram
