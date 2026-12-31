/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.FiberedCategory.Cleavage.Point
public import QPainleve.CategoryTheory.FiberedCategory.Fiber.CategoricalPullback
public import QPainleve.CategoryTheory.FiberedCategory.Tower.Projection
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import all QPainleve.CategoryTheory.FiberedCategory.Tower.Projection
import all QPainleve.CategoryTheory.FiberedCategory.Tower.Fiber

/-! # The 2-fibre product of a tower along a cartesian family

The comparison from the top fibre to the total fibre endowed with
a trivialization of its image is an equivalence on each fibre.
-/

public noncomputable section

namespace CategoryTheory.Functor.Cleavage

open Fiber Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe u v

variable {C S : Type*} [Category* C] [Category* S] {E D : Type (max u v)} [Category.{v} E]
    [Category.{v} D] {p : E ⥤ D} {q : D ⥤ S} [p.IsFibered] [q.IsFibered]
    (L : p.Cleavage) (K : q.Cleavage) (T : C ⥤ D)
    (hT : ∀ ⦃U V : C⦄ (f : U ⟶ V), q.IsCartesian (q.map (T.map f)) (T.map f))

attribute [local instance] IsFibered.tower

local notation "A " X:arg => Fiber.mk (p := q) (a := T.obj (unop (LocallyDiscrete.as X))) rfl
local notation "B" => T ⋙ q
local notation "M" => L.tower K
local notation "F" => T.op.toPseudofunctor.comp L.pseudofunctor
local notation "P" => Pseudofunctor.whiskerLeft
  (Functor.toPseudofunctor (Functor.op (T ⋙ q))) (L.towerStrongTrans K)
local notation "W" => TauCeti.Stack.twoFiberProduct (K.point T hT) (P)

/-- The comparison puts the object in the total fibre and records
the identification of its projection with the given parameter. -/
def towerPointFunctor (X : LocallyDiscrete Cᵒᵖ) : (F).obj X ⥤ (W).obj X :=
  (projectionIso p q (A X)).inverse ⋙
    toCategoricalPullback (projection p q _) (A X)
      (default : (TauCeti.Stack.terminal.{max u v, v} (C := C)).obj X)

instance (X : LocallyDiscrete Cᵒᵖ) : (L.towerPointFunctor K T hT X).IsEquivalence := by
  change ((projectionIso p q (A X)).toEquivalence.inverse ⋙
    toCategoricalPullback (projection p q _) (A X)
      (default : (TauCeti.Stack.terminal.{max u v, v} (C := C)).obj X)).IsEquivalence
  infer_instance

local notation "j" => L.towerPointFunctor K T hT

variable {X Y Z : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y)

@[simp] theorem fiberInclusion_obj_towerPointFunctor_obj_snd (x : Fiber p (T.obj X.as.unop)) :
    fiberInclusion.obj ((j X).obj x).snd = fiberInclusion.obj x := by rfl

@[simp] theorem fiberInclusion_map_towerPointFunctor_map_snd {x y : Fiber p (T.obj X.as.unop)}
    (a : x ⟶ y) :
    fiberInclusion.map ((j X).map a).snd =
      eqToHom (L.fiberInclusion_obj_towerPointFunctor_obj_snd K T hT x) ≫ fiberInclusion.map a ≫
        eqToHom (L.fiberInclusion_obj_towerPointFunctor_obj_snd K T hT y).symm := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

include hT in
omit [q.IsFibered] in
private theorem isCartesian_lift (x : Fiber p (T.obj X.as.unop)) :
    (p ⋙ q).IsCartesian ((B).map f.as.unop) (L.hom (T.map f.as.unop) x) := by
  have := hT f.as.unop
  exact IsCartesian.tower p q (q.map (T.map f.as.unop)) (L.hom (T.map f.as.unop) x)
    (T.map f.as.unop)

-- Factor the chosen lift in the top fibration through the lift in the tower.
private def towerPointIso (x : Fiber p (T.obj X.as.unop)) :
    ((j Y).obj (L.obj (T.map f.as.unop) x)).snd ≅
      (M).obj ((B).map f.as.unop) ((j X).obj x).snd :=
  @isoOfIsCartesian _ _ _ _ (p ⋙ q) _ _ _ _ _ ((B).map f.as.unop)
    (L.hom (T.map f.as.unop) x) ((M).hom ((B).map f.as.unop) ((j X).obj x).snd)
    (L.isCartesian_lift T hT f x) ((M).isCartesian _ _)

local notation "e" => L.towerPointIso K T hT

private theorem towerPointIso_hom_fac (x : Fiber p (T.obj X.as.unop)) :
    fiberInclusion.map (e f x).hom ≫ (M).hom ((B).map f.as.unop) ((j X).obj x).snd =
      L.hom (T.map f.as.unop) x :=
  @isoOfIsCartesian_hom_fac _ _ _ _ (p ⋙ q) _ _
    ((j Y).obj (L.obj (T.map f.as.unop) x)).snd
    ((M).obj ((B).map f.as.unop) ((j X).obj x).snd) _ ((B).map f.as.unop)
    (L.hom (T.map f.as.unop) x) ((M).hom ((B).map f.as.unop) ((j X).obj x).snd)
    (L.isCartesian_lift T hT f x) ((M).isCartesian _ _)

/-- The parameter identification is induced by the defining equality of the top fibre. -/
@[simp] theorem fiberInclusion_map_towerPointFunctor_obj_iso_hom (x : Fiber p (T.obj X.as.unop)) :
    fiberInclusion.map ((j X).obj x).iso.hom = eqToHom (by
      refine x.property.symm.trans ?_
      refine (congrArg p.obj
        (L.fiberInclusion_obj_towerPointFunctor_obj_snd K T hT x).symm).trans ?_
      generalize ((j X).obj x).snd = y
      rw [Pseudofunctor.whiskerLeft_app, towerStrongTrans_app]
      rfl) := by
  change fiberInclusion.map (eqToHom
    ((projectionIso p q (A X)).inverse.obj x).property.symm) = _
  rw [eqToHom_map]
  rfl

-- Compute the whiskered naturality component via the based functor.
-- Its endpoints here use the implementation of towerStrongTrans.
private theorem projection_fac (x : Fiber (p ⋙ q) ((B).obj X.as.unop)) :
    fiberInclusion.map (((P).naturality f).hom.toNatTrans.app x) ≫
      K.hom ((B).map f.as.unop) ((projection p q _).obj x) =
        p.map ((M).hom ((B).map f.as.unop) x) := by
  let : (BasedCategory.ofFunctor (p ⋙ q)).p.IsFibered := IsFibered.tower p q
  let : (BasedCategory.ofFunctor q).p.IsFibered := inferInstanceAs q.IsFibered
  have a := (towerProjection p q).fiberFunctorPullbackIso_inv_app_fac (M) K ((B).map f.as.unop) x
  erw [BasedFunctor.mapCleavageHom_eq] at a
  exact a

private theorem towerPointIso_comm (x : Fiber p (T.obj X.as.unop)) :
    (K.pointIso T hT f).hom ≫ (K.pullback ((B).map f.as.unop)).map ((j X).obj x).iso.hom =
      ((j Y).obj (L.obj (T.map f.as.unop) x)).iso.hom ≫
        (projection p q _).map (e f x).hom ≫
          ((P).naturality f).hom.toNatTrans.app ((j X).obj x).snd := by
  apply K.hom_ext
  erw [fiberInclusion.map_comp, Category.assoc, K.pullback_map_fac,
    ← Category.assoc, pointIso_hom_fac, fiberInclusion_map_towerPointFunctor_obj_iso_hom,
    fiberInclusion.map_comp, Category.assoc, fiberInclusion.map_comp, Category.assoc,
    projection_fac, fiberInclusion_map_towerPointFunctor_obj_iso_hom]
  have hx := IsHomLift.fac' p (T.map f.as.unop) (L.hom (T.map f.as.unop) x)
  erw [← p.map_comp, towerPointIso_hom_fac, hx]
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

open Limits TauCeti.Stack

private def towerPointNaturality :
    ((F).map f).toFunctor ⋙ j Y ≅ j X ⋙ ((W).map f).toFunctor :=
  NatIso.ofComponents (fun x ↦ CategoricalPullback.mkIso
    (eqToIso (Subsingleton.elim _ _)) (e f x) (by
      change 𝟙 _ ≫ (twoFiberProduct.mapIso (K.point T hT) (P) f.as ((j X).obj x)).hom =
        ((j Y).obj (L.obj (T.map f.as.unop) x)).iso.hom ≫ (projection p q _).map (e f x).hom
      erw [Category.id_comp, twoFiberProduct.mapIso_hom]
      erw [← cancel_mono (((P).naturality f).hom.toNatTrans.app ((j X).obj x).snd),
        Category.assoc, Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app,
        Category.comp_id, Category.assoc]
      exact L.towerPointIso_comm K T hT f x))
    (fun {x y} a ↦ by
      apply CategoricalPullback.hom_ext
      · exact Subsingleton.elim _ _
      · apply (M).hom_ext
        erw [fiberInclusion.map_comp, Category.assoc, towerPointIso_hom_fac,
          fiberInclusion.map_comp, Category.assoc, (M).pullback_map_fac,
          ← Category.assoc, towerPointIso_hom_fac]
        exact L.pullback_map_fac (T.map f.as.unop) a)

/-- Reindexing the top family along a cartesian family identifies it
with the 2-fibre product of the tower along the corresponding point. -/
def towerPointComparison : F ⟶ W :=
  .ofComponents (fun X ↦ j X) (fun f ↦ L.towerPointNaturality K T hT f)
    (fun X x ↦ by
      apply CategoricalPullback.hom_ext
      · exact Subsingleton.elim _ _
      · apply Fiber.hom_ext
        erw [fiberInclusion.map_comp, ← Pseudofunctor.mapId'_eq_mapId (W),
          twoFiberProduct.mapId'_hom_app_snd,
          Pseudofunctor.mapId'_eq_mapId,
          (M).fiberInclusion_map_comp_mapId_hom_app (B),
          towerPointIso_hom_fac]
        exact (L.fiberInclusion_map_comp_mapId_hom_app T X x).symm)
    (fun {X Y Z} f g x ↦ by
      apply CategoricalPullback.hom_ext
      · exact Subsingleton.elim _ _
      · have := (M).isCartesian_hom_comp_hom ((B).map g.as.unop) ((B).map f.as.unop)
          ((B).map (f ≫ g).as.unop) ((B).map_comp _ _).symm ((j X).obj x).snd
        apply hom_ext_of_isCartesian ((B).map (f ≫ g).as.unop)
          ((M).hom ((B).map g.as.unop) ((M).obj ((B).map f.as.unop) ((j X).obj x).snd) ≫
            (M).hom ((B).map f.as.unop) ((j X).obj x).snd)
        erw [fiberInclusion.map_comp, ← Pseudofunctor.mapComp'_eq_mapComp (W),
          twoFiberProduct.mapComp'_hom_app_snd,
          Pseudofunctor.mapComp'_eq_mapComp, Category.assoc,
          (M).comp_mapComp_hom_app_fac (B) f g,
          towerPointIso_hom_fac, fiberInclusion.map_comp,
          Category.assoc (fiberInclusion.map ((j Z).map
            (((F).mapComp f g).hom.toNatTrans.app x)).snd),
          fiberInclusion.map_comp ((L.towerPointNaturality K T hT g).hom.app
            (((F).map f).toFunctor.obj x)).snd, Category.assoc (fiberInclusion.map (e g _).hom),
          (M).pullback_map_fac_assoc,
          towerPointIso_hom_fac, ← Category.assoc _ ((M).hom _ _), towerPointIso_hom_fac]
        exact (L.comp_mapComp_hom_app_fac T f g x).symm)

@[simp] theorem towerPointComparison_app (U : LocallyDiscrete Cᵒᵖ) :
    ((L.towerPointComparison K T hT).app U).toFunctor = j U := by rfl

/-- The transition of the comparison factors the top lift through the tower lift. -/
@[simp]
theorem towerPointComparison_naturality_hom_app_snd_fac (x : Fiber p (T.obj X.as.unop)) :
    fiberInclusion.map (((L.towerPointComparison K T hT).naturality f).hom.toNatTrans.app x).snd ≫
      (M).hom (q.map (T.map f.as.unop))
        (((L.towerPointComparison K T hT).app X).toFunctor.obj x).snd =
        eqToHom (by
          rw [Cat.Hom.comp_toFunctor, towerPointComparison_app]
          exact L.fiberInclusion_obj_towerPointFunctor_obj_snd K T hT _) ≫
        L.hom (T.map f.as.unop) x ≫ eqToHom (by
          rw [towerPointComparison_app]
          exact (L.fiberInclusion_obj_towerPointFunctor_obj_snd K T hT x).symm) := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  exact L.towerPointIso_hom_fac K T hT f x

instance (U : LocallyDiscrete Cᵒᵖ) :
    ((L.towerPointComparison K T hT).app U).toFunctor.IsEquivalence := by
  rw [towerPointComparison_app]
  infer_instance

end CategoryTheory.Functor.Cleavage
