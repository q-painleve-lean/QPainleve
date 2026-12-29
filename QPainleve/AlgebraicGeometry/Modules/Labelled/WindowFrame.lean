/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Labelled.Tensor.Lines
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

namespace AlgebraicGeometry.Scheme.Modules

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
@[expose] def windowLine : P.FullSubcategory ⥤ 𝓛 :=
  Core.functorToCore ((Inv).lift (W) hw)

local notation "F" => windowLine P σ t hw

@[simp] theorem windowLine_obj (M : P.FullSubcategory) :
    ((F).obj M).of.obj = (windowFunctor t).obj ((U).obj M) := by rfl

@[simp] theorem windowLine_map {M N : P.FullSubcategory} (a : M ⟶ N) :
    ((F).map a).iso.hom.hom = (windowFunctor t).map ((U).map a) := by rfl

variable (L : Core (InvertibleSheaf Y))

/-- The intersection transforms with weight one under twists. -/
def windowLineTensorIso : (F) ⋙ tensorRight L ≅ (T).obj L ⋙ (F) := by
  refine NatIso.ofComponents (fun M ↦ Core.isoMk ((Inv).isoMk
    ((windowFunctorTensorIso t L.of.obj).app ((U).obj M)))) ?_
  intro M N f
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  exact (windowFunctorTensorIso t L.of.obj).hom.naturality ((U).map f)

local notation "E" => windowLineTensorIso P h σ t hw

@[simp] theorem windowLineTensorIso_hom_app (M : P.FullSubcategory) :
    (((E) L).hom.app M).iso.hom.hom =
      (windowFunctorTensorIso t L.of.obj).hom.app ((U).obj M) := by rfl

@[simp] theorem windowLineTensorIso_inv_app (M : P.FullSubcategory) :
    (((E) L).inv.app M).iso.hom.hom =
      (windowFunctorTensorIso t L.of.obj).inv.app ((U).obj M) := by rfl

/-- Compatibility with arbitrary changes of the twisting line. -/
@[reassoc] theorem windowLineTensorIso_naturality {K L : Core (InvertibleSheaf Y)}
    (g : K ⟶ L) (M : P.FullSubcategory) :
    (F).obj M ◁ g ≫ ((E) L).hom.app M =
      ((E) K).hom.app M ≫ (F).map (((T).map g).app M) := by
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  let a : K.of.obj ≅ L.of.obj := (Inv).ι.mapIso g.iso
  let N := (U).obj M
  change (windowFunctor t).obj N ◁ a.hom ≫ (windowFunctorTensorIso t L.of.obj).hom.app N =
    (windowFunctorTensorIso t K.of.obj).hom.app N ≫
      (windowFunctor t).map ((Mod.Labelled.select σ).map ((tensorByIso a).hom.app M.obj))
  have ha : (Mod.Labelled.select σ).map ((tensorByIso a).hom.app M.obj) =
      (tensorByIso a).hom.app N := by
    apply Mod.Labelled.hom_ext
    rw [select_map_iso, tensorByIso_hom_app_iso, tensorByIso_hom_app_iso]
    rfl
  rw [ha]
  exact windowFunctorTensorIso_naturality_right t K.of.obj a N

/-- The window rigidified by a chosen identification with the unit line.
Morphisms must preserve this identification. -/
abbrev WindowFrame := CostructuredArrow (F) (𝟙_ 𝓛)

variable [P.IsClosedUnderIsomorphisms]

local notation "A₀" => CostructuredArrow.tensorAction (F) (T)

instance : (A₀).IsEquivalence := by
  let (L : 𝓛) : (tensorRight L).IsEquivalence :=
    (tensorRightEquivalenceOfIso L.of.tensorDualUnitIso
      L.of.dualTensorUnitIso).core.isEquivalence_functor
  exact CostructuredArrow.isEquivalence_tensorAction (F) (T) (E)
    (fun g M ↦ windowLineTensorIso_naturality P h σ t hw g M)

/-- Recover all diagrams by tensoring a framed one by an arbitrary line. -/
def windowFrameEquivalence : WindowFrame P σ t hw × 𝓛 ≌ P.FullSubcategory :=
  (A₀).asEquivalence

local notation "B₀" => windowFrameEquivalence P h σ t hw

@[simp] theorem windowFrameEquivalence_functor : (B₀).functor = (A₀) := by rfl

/-- Compute the labelled module before simplifying the underlying window functor. -/
@[simp↓] theorem windowFrameEquivalence_functor_obj_obj (X : WindowFrame P σ t hw × 𝓛) :
    ((B₀).functor.obj X).obj = (tensorBy X.2.of.obj).obj X.1.left.obj := by
  simp only [windowFrameEquivalence_functor, CostructuredArrow.tensorAction_obj,
    tensorLines_obj_obj]

@[simp] theorem windowFrameEquivalence_functor_map {X Z : WindowFrame P σ t hw × 𝓛} (f : X ⟶ Z) :
    ((B₀).functor.map f).hom =
      eqToHom (windowFrameEquivalence_functor_obj_obj P h σ t hw X) ≫
        ((tensorByIso ((Inv).ι.mapIso f.2.iso)).hom.app X.1.left.obj ≫
        (tensorBy Z.2.of.obj).map f.1.left.hom) ≫
        eqToHom (windowFrameEquivalence_functor_obj_obj P h σ t hw Z).symm := by
  rw [CategoryTheory.Functor.congr_hom (windowFrameEquivalence_functor P h σ t hw),
    ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom, ObjectProperty.eqToHom_hom,
    CostructuredArrow.tensorAction_map, ObjectProperty.FullSubcategory.comp_hom]
  rfl

/-- Under this equivalence the window line is the second coordinate. -/
def windowFrameLineIso : (B₀).functor ⋙ (F) ≅ CategoryTheory.Prod.snd _ _ :=
  CategoryTheory.Functor.isoWhiskerRight (eqToIso (windowFrameEquivalence_functor P h σ t hw))
    (F) ≪≫ CostructuredArrow.tensorActionCompIso (F) (T) (E)
      (fun g M ↦ windowLineTensorIso_naturality P h σ t hw g M)

@[simp] theorem windowFrameLineIso_hom_app (X : WindowFrame P σ t hw × 𝓛) :
    (windowFrameLineIso P h σ t hw).hom.app X =
      (F).map ((eqToHom (windowFrameEquivalence_functor P h σ t hw)).app X) ≫
        ((E) X.2).inv.app X.1.left ≫ X.1.hom ▷ X.2 ≫ (λ_ X.2).hom := by
  simp [windowFrameLineIso]
  rfl

@[simp] theorem windowFrameLineIso_inv_app (X : WindowFrame P σ t hw × 𝓛) :
    (windowFrameLineIso P h σ t hw).inv.app X =
      ((λ_ X.2).inv ≫ inv X.1.hom ▷ X.2 ≫ ((E) X.2).hom.app X.1.left) ≫
        (F).map ((eqToHom (windowFrameEquivalence_functor P h σ t hw).symm).app X) := by
  simp [windowFrameLineIso]
  rfl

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

/-- The diagram underlying the inverse frame is the original diagram
twisted by the dual of its own window line. -/
@[simps! hom inv] def windowFrameInverseIso (M : P.FullSubcategory) :
    ((B₀).inverse.obj M).1.left ≅ ((T).obj (Core.mk ((F).obj M).of.dual)).obj M :=
  let L := (F).obj M
  let a := (windowFrameInverseLineIso P h σ t hw).app M
  let N := ((B₀).inverse.obj M).1.left
  let i : ((T).obj L).obj N ≅ M :=
    ((T).mapIso a.symm).app N ≪≫
      (eqToIso (windowFrameEquivalence_functor P h σ t hw)).symm.app ((B₀).inverse.obj M) ≪≫
      (B₀).counitIso.app M
  (tensorLinesUnitIso P h L).app N ≪≫ ((T).obj (Core.mk L.of.dual)).mapIso i

end AlgebraicGeometry.Scheme.Modules
