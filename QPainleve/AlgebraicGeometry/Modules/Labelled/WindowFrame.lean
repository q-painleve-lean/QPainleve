/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Labelled.Tensor.Lines
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import QPainleve.CategoryTheory.Comma.TensorAction
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Select
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Tensor.Window

/-! # Factoring out an invertible intersection from a groupoid of labelled modules -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod.Labelled
open scoped CategoryTheory.Obj
open TauCeti.AlgebraicGeometry

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace CategoryTheory.ObjectProperty

variable {Y : Scheme.{u}} {A : Y.Modules} [MonObj A] {I G : Type*}
    (P : ObjectProperty (Mod.Labelled I G A))
    (h : ∀ (L : InvertibleSheaf Y) M, P M → P ((tensorBy L.obj).obj M))

local notation "𝓛" => Core (InvertibleSheaf Y)

variable {J B : Type*} (σ : J → B → I × G) (t : J → B)

local notation "U" => P.ι ⋙ Mod.Labelled.select σ
local notation "W" => (U) ⋙ windowFunctor t
local notation "T" => tensorLines P h
local notation "Inv" => TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y

variable (hw : ∀ M : P.FullSubcategory, TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y
    ((windowFunctor t).obj ((Mod.Labelled.select σ).obj M.obj)))

/-- The selected intersection viewed as a line, with isomorphisms induced
by those of the whole labelled module. -/
def windowLine : P.FullSubcategory ⥤ 𝓛 :=
  Core.functorToCore ((Inv).lift (W) hw)

local notation "F" => windowLine P σ t hw

@[simp] theorem windowLine_obj (M : P.FullSubcategory) :
    ((F).obj M).of.obj = (windowFunctor t).obj ((U).obj M) := by rfl

@[simp] theorem windowLine_map {M N : P.FullSubcategory} (a : M ⟶ N) :
    ((F).map a).iso.hom.hom =
      eqToHom (windowLine_obj P σ t hw M) ≫ (windowFunctor t).map ((U).map a) ≫
        eqToHom (windowLine_obj P σ t hw N).symm := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

variable (L : Core (InvertibleSheaf Y))

local notation "V" => Mod.Labelled.select σ ⋙ windowFunctor t
local notation "H" L:arg M:arg =>
  congrArg (CategoryTheory.Functor.obj (V)) (tensorLines_obj_obj P h L M)
local notation "J" L:arg M:arg =>
  congrArg (CategoryTheory.Functor.obj
    (tensorRight (ObjectProperty.FullSubcategory.obj (Core.of L)))) (windowLine_obj P σ t hw M)

/-- The intersection transforms with weight one under twists. -/
def windowLineTensorIso : (F) ⋙ tensorRight L ≅ (T).obj L ⋙ (F) := by
  refine NatIso.ofComponents (fun M ↦ Core.isoMk ((Inv).isoMk
    ((windowFunctorTensorIso t L.of.obj).app ((U).obj M) ≪≫ eqToIso (H L M).symm))) ?_
  intro M N f
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  let e := windowFunctorTensorIso (A := A) t L.of.obj
  change ((windowFunctor t).map ((U).map f) ▷ L.of.obj) ≫
      (e.hom.app ((U).obj N) ≫ eqToHom (H L N).symm) =
    (e.hom.app ((U).obj M) ≫ eqToHom (H L M).symm) ≫ (V).map (((T).obj L).map f).hom
  rw [tensorLines_obj_map]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc]
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact e.hom.naturality_assoc ((U).map f) _

local notation "E" => windowLineTensorIso P h σ t hw

@[simp] theorem windowLineTensorIso_hom_app (M : P.FullSubcategory) :
    (((E) L).hom.app M).iso.hom.hom =
      eqToHom (J L M) ≫ (windowFunctorTensorIso t L.of.obj).hom.app ((U).obj M) ≫
        eqToHom ((windowLine_obj P σ t hw (((T).obj L).obj M)).trans (H L M)).symm := by
  erw [eqToHom_refl, Category.id_comp]
  rfl

@[simp] theorem windowLineTensorIso_inv_app (M : P.FullSubcategory) :
    (((E) L).inv.app M).iso.hom.hom =
      eqToHom ((windowLine_obj P σ t hw (((T).obj L).obj M)).trans (H L M)) ≫
        (windowFunctorTensorIso t L.of.obj).inv.app ((U).obj M) ≫ eqToHom (J L M).symm := by
  erw [eqToHom_refl (p := (J L M).symm), Category.comp_id]
  rfl

/-- Compatibility with arbitrary changes of the twisting line. -/
@[reassoc] theorem windowLineTensorIso_naturality {K L : Core (InvertibleSheaf Y)}
    (g : K ⟶ L) (M : P.FullSubcategory) :
    (F).obj M ◁ g ≫ ((E) L).hom.app M =
      ((E) K).hom.app M ≫ (F).map (((T).map g).app M) := by
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  let a : K.of.obj ≅ L.of.obj := (Inv).ι.mapIso g.iso
  let N := (U).obj M
  change (windowFunctor t).obj N ◁ a.hom ≫
      ((windowFunctorTensorIso t L.of.obj).hom.app N ≫ eqToHom (H L M).symm) =
    ((windowFunctorTensorIso t K.of.obj).hom.app N ≫ eqToHom (H K M).symm) ≫
      (V).map (((T).map g).app M).hom
  rw [tensorLines_map_app]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc]
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have ha : (Mod.Labelled.select σ).map ((tensorByIso a).hom.app M.obj) =
      (tensorByIso a).hom.app N := by
    apply Mod.Labelled.hom_ext
    rw [select_map_iso, tensorByIso_hom_app_iso, tensorByIso_hom_app_iso]
    rfl
  erw [← Category.assoc, ← Category.assoc]
  refine congrArg (fun k ↦ k ≫ eqToHom (H L M).symm) ?_
  change _ = _ ≫ (windowFunctor t).map ((Mod.Labelled.select σ).map
    ((tensorByIso a).hom.app M.obj))
  rw [ha]
  exact windowFunctorTensorIso_naturality_right t K.of.obj a N

/-- The window rigidified by a chosen identification with the unit line.
Morphisms must preserve this identification. -/
abbrev WindowFrame := CostructuredArrow (F) (𝟙_ 𝓛)

variable [P.IsClosedUnderIsomorphisms]

local notation "A₀" => CategoryTheory.Functor.tensorAction (F) (T)

instance : (A₀).IsEquivalence := by
  let (L : 𝓛) : (tensorRight L).IsEquivalence :=
    (tensorRightEquivalenceOfIso L.of.tensorDualUnitIso
      L.of.dualTensorUnitIso).core.isEquivalence_functor
  exact CategoryTheory.Functor.isEquivalence_tensorAction (F) (T) (E)
    (fun g M ↦ windowLineTensorIso_naturality P h σ t hw g M)

/-- Recover all diagrams by tensoring a framed one by an arbitrary line. -/
def windowFrameEquivalence : WindowFrame P σ t hw × 𝓛 ≌ P.FullSubcategory :=
  (A₀).asEquivalence

local notation "B₀" => windowFrameEquivalence P h σ t hw

@[simp] theorem windowFrameEquivalence_functor : (B₀).functor = (A₀) := by rfl

theorem windowFrameEquivalence_functor_obj (X : WindowFrame P σ t hw × 𝓛) :
    (B₀).functor.obj X = ((T).obj X.2).obj X.1.left := by
  rw [windowFrameEquivalence_functor, CategoryTheory.Functor.tensorAction_obj]

/-- Compute the labelled module before simplifying the underlying window functor. -/
@[simp↓] theorem windowFrameEquivalence_functor_obj_obj (X : WindowFrame P σ t hw × 𝓛) :
    ((B₀).functor.obj X).obj = (tensorBy X.2.of.obj).obj X.1.left.obj := by
  rw [windowFrameEquivalence_functor_obj, tensorLines_obj_obj]

@[simp] theorem windowFrameEquivalence_functor_map {X Z : WindowFrame P σ t hw × 𝓛} (f : X ⟶ Z) :
    ((B₀).functor.map f).hom =
      eqToHom (windowFrameEquivalence_functor_obj_obj P h σ t hw X) ≫
        ((tensorByIso ((Inv).ι.mapIso f.2.iso)).hom.app X.1.left.obj ≫
        (tensorBy Z.2.of.obj).map f.1.left.hom) ≫
        eqToHom (windowFrameEquivalence_functor_obj_obj P h σ t hw Z).symm := by
  rw [CategoryTheory.Functor.congr_hom (windowFrameEquivalence_functor P h σ t hw),
    ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom, ObjectProperty.eqToHom_hom,
    CategoryTheory.Functor.tensorAction_map]
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom,
    tensorLines_map_app, tensorLines_obj_map, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- Under this equivalence the window line is the second coordinate. -/
def windowFrameLineIso : (B₀).functor ⋙ (F) ≅ CategoryTheory.Prod.snd _ _ :=
  CategoryTheory.Functor.isoWhiskerRight (eqToIso (windowFrameEquivalence_functor P h σ t hw))
    (F) ≪≫ CategoryTheory.Functor.tensorActionCompIso (F) (T) (E)
      (fun g M ↦ windowLineTensorIso_naturality P h σ t hw g M)

@[simp] theorem windowFrameLineIso_hom_app (X : WindowFrame P σ t hw × 𝓛) :
    (windowFrameLineIso P h σ t hw).hom.app X =
      (F).map ((eqToHom (windowFrameEquivalence_functor P h σ t hw)).app X) ≫
        (F).map (eqToHom (CategoryTheory.Functor.tensorAction_obj (F) (T) X)) ≫
        ((E) X.2).inv.app X.1.left ≫ X.1.hom ▷ X.2 ≫ (λ_ X.2).hom := by
  simp [windowFrameLineIso]

@[simp] theorem windowFrameLineIso_inv_app (X : WindowFrame P σ t hw × 𝓛) :
    (windowFrameLineIso P h σ t hw).inv.app X =
      ((λ_ X.2).inv ≫ inv X.1.hom ▷ X.2 ≫ ((E) X.2).hom.app X.1.left ≫
        (F).map (eqToHom (CategoryTheory.Functor.tensorAction_obj (F) (T) X).symm)) ≫
        (F).map ((eqToHom (windowFrameEquivalence_functor P h σ t hw).symm).app X) := by
  simp [windowFrameLineIso]

/-- Projection to the line after taking the inverse recovers the original
intersection, naturally in the labelled module. -/
def windowFrameInverseLineIso :
    (B₀).inverse ⋙ CategoryTheory.Prod.snd _ _ ≅ (F) :=
  Iso.inverseCompIso (G := (B₀)) (windowFrameLineIso P h σ t hw).symm

@[simp] theorem windowFrameInverseLineIso_hom_app (M : P.FullSubcategory) :
    (windowFrameInverseLineIso P h σ t hw).hom.app M =
      (windowFrameLineIso P h σ t hw).inv.app ((B₀).inverse.obj M) ≫
        (F).map ((B₀).counitIso.hom.app M) := by
  exact Iso.inverseCompIso_hom_app (G := (B₀)) (windowFrameLineIso P h σ t hw).symm M

@[simp] theorem windowFrameInverseLineIso_inv_app (M : P.FullSubcategory) :
    (windowFrameInverseLineIso P h σ t hw).inv.app M =
      (F).map ((B₀).counitIso.inv.app M) ≫
        (windowFrameLineIso P h σ t hw).hom.app ((B₀).inverse.obj M) := by
  exact Iso.inverseCompIso_inv_app (G := (B₀)) (windowFrameLineIso P h σ t hw).symm M

/-- Twisting the inverse frame by the original window line recovers the input diagram. -/
def windowFrameInverseTwistIso (M : P.FullSubcategory) :
    ((T).obj ((F).obj M)).obj ((B₀).inverse.obj M).1.left ≅ M :=
  ((T).mapIso ((windowFrameInverseLineIso P h σ t hw).app M).symm).app
      ((B₀).inverse.obj M).1.left ≪≫
    (eqToIso (windowFrameEquivalence_functor_obj P h σ t hw ((B₀).inverse.obj M))).symm ≪≫
    (B₀).counitIso.app M

@[simp] theorem windowFrameInverseTwistIso_hom (M : P.FullSubcategory) :
    (windowFrameInverseTwistIso P h σ t hw M).hom =
      ((T).map ((windowFrameInverseLineIso P h σ t hw).inv.app M)).app
          ((B₀).inverse.obj M).1.left ≫
        eqToHom (windowFrameEquivalence_functor_obj P h σ t hw ((B₀).inverse.obj M)).symm ≫
        (B₀).counitIso.hom.app M := by rfl

@[simp] theorem windowFrameInverseTwistIso_inv (M : P.FullSubcategory) :
    (windowFrameInverseTwistIso P h σ t hw M).inv =
      ((B₀).counitIso.inv.app M ≫
        eqToHom (windowFrameEquivalence_functor_obj P h σ t hw ((B₀).inverse.obj M))) ≫
        ((T).map ((windowFrameInverseLineIso P h σ t hw).hom.app M)).app
          ((B₀).inverse.obj M).1.left := by rfl

/-- The diagram underlying the inverse frame is the original diagram
twisted by the dual of its own window line. -/
def windowFrameInverseIso (M : P.FullSubcategory) :
    ((B₀).inverse.obj M).1.left ≅ ((T).obj (Core.mk ((F).obj M).of.dual)).obj M :=
  let L := (F).obj M
  let N := ((B₀).inverse.obj M).1.left
  (tensorLinesUnitIso P h L).app N ≪≫
    ((T).obj (Core.mk L.of.dual)).mapIso (windowFrameInverseTwistIso P h σ t hw M)

variable (M : P.FullSubcategory)

local notation "L₀" => CategoryTheory.Functor.obj (F) M
local notation "D₀" => CategoryTheory.Functor.obj (T)
  (Core.mk (InvertibleSheaf.dual (Core.of (L₀))))

@[simp] theorem windowFrameInverseIso_hom :
    (windowFrameInverseIso P h σ t hw M).hom =
      (tensorLinesUnitIso P h (L₀)).hom.app ((B₀).inverse.obj M).1.left ≫
        (D₀).map (windowFrameInverseTwistIso P h σ t hw M).hom := by rfl

@[simp] theorem windowFrameInverseIso_inv :
    (windowFrameInverseIso P h σ t hw M).inv =
      (D₀).map (windowFrameInverseTwistIso P h σ t hw M).inv ≫
        (tensorLinesUnitIso P h (L₀)).inv.app ((B₀).inverse.obj M).1.left := by rfl

end CategoryTheory.ObjectProperty
