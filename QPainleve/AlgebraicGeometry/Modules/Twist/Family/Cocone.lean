/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Twist.Family.Basic
import TauCeti.CategoryTheory.Bicategory.Functor.Cat

/-!
# Varying the base of a fixed family of weight spaces
-/

public noncomputable section

open CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry.Descent

universe u

namespace AlgebraicGeometry.Scheme.Modules.WeightDiagram

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}} (p : Cocone S)
    {M : Type*} [AddMonoid M] (L : Discrete M ⥤ p.pt.Modules) [L.LaxMonoidal]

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
      Functor.comp_obj, Category.comp_id]
    have H := modulesPseudofunctor.mapComp'_hom_app_comp_mapId'_hom_app
      (S.map (𝟙 X)).op.toLoc (by rw [S.map_id]; rfl) (p.ι.app X).op.toLoc (L.obj ⟨m⟩)
    exact (congrArg₂ (· ≫ ·)
      (modulesPseudofunctor_mapComp'_hom_toNatTrans_app (p.ι.app X) (S.map (𝟙 X))
        (p.ι.app X) (p.w (𝟙 X)) (L.obj ⟨m⟩))
      (modulesPseudofunctor_mapId'_hom_app (S.map (𝟙 X)) (S.map_id X)
        ((pullback (p.ι.app X)).obj (L.obj ⟨m⟩)))).symm.trans H
  map_comp {X Y Z} f g m := by
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
      Functor.comp_obj, Category.comp_id]
    generalize_proofs
    generalize S.map (f ≫ g) = k, p.ι.app X = r, p.ι.app Y = q at *
    subst k r q
    simp only [pullbackCongr, eqToIso_refl, Iso.refl_inv, NatTrans.id_app, Category.id_comp,
      pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app, Category.assoc]
    simp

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
