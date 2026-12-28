/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Twist.BaseChange
public import QPainleve.AlgebraicGeometry.Modules.Pullback.Diagram
public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Basic
public import QPainleve.CategoryTheory.Bicategory.Monoidal.Composition

/-!
# Modules over twisted sums of weight spaces in families

Over a diagram of schemes we specify the change of base only on weight
spaces and on global units. The unit and composition equations on weights
then give the corresponding equations on the full twisted algebra, hence
coherent pullback functors for its left modules.
-/

public noncomputable section

open CategoryTheory Bicategory Opposite TauCeti
open scoped CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {C : Type*} [Category* C] (S : C ⥤ Scheme.{u}) (M : Type*) [AddMonoid M]

/-- Multiplicative families of weight spaces varying over a diagram of schemes.
Neither the products nor the transitions need to be isomorphisms. -/
structure WeightDiagram where
  /-- The graded pieces over each base. -/
  weight (X : C) : Discrete M ⥤ (S.obj X).Modules
  /-- Unit and multiplication on the pieces. -/
  [lax (X : C) : (weight X).LaxMonoidal]
  /-- The map from the new weights to the old weights after pullback. -/
  map {X Y : C} (f : X ⟶ Y) : weight X ⟶ weight Y ⋙ pullback (S.map f)
  /-- Transitions preserve products and units. -/
  [monoidal {X Y : C} (f : X ⟶ Y) : NatTrans.IsMonoidal (map f)]
  /-- The change of weights along an identity is canonical. -/
  map_id (X : C) (m : M) :
    (map (𝟙 X)).app ⟨m⟩ ≫ (pullbackCongr (S.map_id X)).hom.app ((weight X).obj ⟨m⟩) ≫
      (pullbackId _).hom.app ((weight X).obj ⟨m⟩) = 𝟙 _
  /-- Changes of weights compose through the canonical pullback comparison. -/
  map_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (m : M) :
    (map (f ≫ g)).app ⟨m⟩ ≫
      (pullbackCongr (S.map_comp f g).symm).inv.app ((weight Z).obj ⟨m⟩) ≫
      (pullbackComp (S.map f) (S.map g)).inv.app ((weight Z).obj ⟨m⟩) =
        (map f).app ⟨m⟩ ≫ (pullback (S.map f)).map ((map g).app ⟨m⟩)

namespace WeightDiagram

attribute [instance] lax monoidal

variable {S} {M : Type} [AddMonoid M] [DecidableEq M] (D : WeightDiagram S M)
    (a : ∀ X, Multiplicative M → Multiplicative M → Γ(S.obj X, ⊤)ˣ)
    [∀ X, IsFactorSet (a X)]
    (h : ∀ {X Y : C} (f : X ⟶ Y) i j, (S.map f).appTop (a Y i j) = (a X i j : Γ(S.obj X, ⊤)))

/-- The comparison of twisted algebras respects identity arrows. -/
theorem twistedTotalBaseChange_id (X : C) :
    (twistedTotalBaseChange (a X) (a X) (h (𝟙 X)) (D.map (𝟙 X))).hom ≫
      ((overDiagram S).mapId (.mk (op X))).hom.toNatTrans.app (twistedTotal (D.weight X) (a X)).X =
        𝟙 _ := by
  apply GradedObject.total_hom_ext (X := (twist (D.weight X) (a X)).gradedMon.X)
  intro m
  erw [overDiagram_mapId_hom_app,
    ιTwistedTotal_baseChange_assoc (a X) (a X) (h (𝟙 X)) (D.map (𝟙 X)),
    NatTrans.naturality_assoc, NatTrans.naturality, reassoc_of% D.map_id X m,
    Category.comp_id]
  rfl

/-- A composite base change acts on the twisted algebra by the two successive maps. -/
theorem twistedTotalBaseChange_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (twistedTotalBaseChange (a Z) (a X) (h (f ≫ g)) (D.map (f ≫ g))).hom ≫
      ((overDiagram S).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app
        (twistedTotal (D.weight Z) (a Z)).X =
      (twistedTotalBaseChange (a Y) (a X) (h f) (D.map f)).hom ≫
        (pullback (S.map f)).map (twistedTotalBaseChange (a Z) (a Y) (h g) (D.map g)).hom := by
  apply GradedObject.total_hom_ext (X := (twist (D.weight X) (a X)).gradedMon.X)
  intro m
  erw [overDiagram_mapComp_hom_app,
    ιTwistedTotal_baseChange_assoc (a Z) (a X) (h (f ≫ g)) (D.map (f ≫ g)),
    ιTwistedTotal_baseChange_assoc (a Y) (a X) (h f) (D.map f),
    NatTrans.naturality_assoc, NatTrans.naturality,
    Functor.comp_map, reassoc_of% D.map_comp f g m,
    ← (pullback (S.map f)).map_comp (ιTwistedTotal (D.weight Y) (a Y) m),
    ιTwistedTotal_baseChange (a Z) (a Y) (h g) (D.map g), (pullback (S.map f)).map_comp]
  rfl

/-- The twisted sums with their induced algebra maps form a family of monoids.
Its pseudofunctor of modules is obtained by applying `MonoidFamily.modules`. -/
@[expose] def twistedTotalFamily : Pseudofunctor.MonoidFamily (overDiagram S) :=
  Pseudofunctor.MonoidFamily.ofOp (P := overDiagram S)
    (fun X ↦ show Mon (S.obj X).Modules from twistedTotal (D.weight X) (a X))
    (fun {X Y} f ↦ by
      let m := twistedTotalBaseChange (a Y) (a X) (h f) (D.map f)
      exact m)
    (fun X ↦ by
      have e := D.twistedTotalBaseChange_id a h X
      exact e)
    (fun f g ↦ by
      have e := D.twistedTotalBaseChange_comp a h f g
      exact e)

/-- The algebra at each object is the prescribed twisted sum. -/
@[simp] theorem twistedTotalFamily_obj (X : LocallyDiscrete Cᵒᵖ) :
    (D.twistedTotalFamily a h).obj X =
      (show Mon (S.obj X.as.unop).Modules from twistedTotal (D.weight X.as.unop) (a X.as.unop)) :=
  rfl

/-- Transitions on the algebra come from the weight maps. -/
@[simp] theorem twistedTotalFamily_map {X Y : C} (f : X ⟶ Y) :
    (D.twistedTotalFamily a h).map f.op.toLoc =
      (show twistedTotal (D.weight X) (a X) ⟶
          (pullback (S.map f)).mapMon.obj (twistedTotal (D.weight Y) (a Y)) from
        twistedTotalBaseChange (a Y) (a X) (h f) (D.map f)) := rfl

/-- If the weight map is invertible, so is the map in the family of algebras. -/
instance {X Y : C} (f : X ⟶ Y) [IsIso (D.map f)] :
    IsIso ((D.twistedTotalFamily a h).map f.op.toLoc) :=
  inferInstanceAs (IsIso (twistedTotalBaseChange (a Y) (a X) (h f) (D.map f)))

end WeightDiagram

end AlgebraicGeometry.Scheme.Modules
