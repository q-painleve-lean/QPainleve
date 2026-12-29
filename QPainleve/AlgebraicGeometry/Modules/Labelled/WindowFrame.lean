/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Labelled.TensorLines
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
@[expose] def windowFrameEquivalence : WindowFrame P σ t hw × 𝓛 ≌ P.FullSubcategory :=
  (A₀).asEquivalence

local notation "B₀" => windowFrameEquivalence P h σ t hw

@[simp] theorem windowFrameEquivalence_functor : (B₀).functor = (A₀) := by rfl

/-- Under this equivalence the window line is the second coordinate. -/
def windowFrameLineIso : (B₀).functor ⋙ (F) ≅ CategoryTheory.Prod.snd _ _ :=
  CostructuredArrow.tensorActionCompIso (F) (T) (E)
    (fun g M ↦ windowLineTensorIso_naturality P h σ t hw g M)

@[simp] theorem windowFrameLineIso_hom_app (X : WindowFrame P σ t hw × 𝓛) :
    (windowFrameLineIso P h σ t hw).hom.app X =
      ((E) X.2).inv.app X.1.left ≫ X.1.hom ▷ X.2 ≫ (λ_ X.2).hom := by
  rfl

@[simp] theorem windowFrameLineIso_inv_app (X : WindowFrame P σ t hw × 𝓛) :
    (windowFrameLineIso P h σ t hw).inv.app X =
      (λ_ X.2).inv ≫ inv X.1.hom ▷ X.2 ≫ ((E) X.2).hom.app X.1.left := by
  rfl

/-- Projection to the line after taking the inverse recovers the original
intersection, naturally in the labelled module. -/
def windowFrameInverseLineIso :
    (B₀).inverse ⋙ CategoryTheory.Prod.snd _ _ ≅ (F) :=
  CategoryTheory.Functor.isoWhiskerLeft (B₀).inverse (windowFrameLineIso P h σ t hw).symm ≪≫
    (CategoryTheory.Functor.associator _ _ _).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight (B₀).counitIso (F) ≪≫
    CategoryTheory.Functor.leftUnitor _

@[simp] theorem windowFrameInverseLineIso_hom_app (M : P.FullSubcategory) :
    (windowFrameInverseLineIso P h σ t hw).hom.app M =
      (windowFrameLineIso P h σ t hw).inv.app ((B₀).inverse.obj M) ≫
        (F).map ((B₀).counitIso.hom.app M) := by
  simp [windowFrameInverseLineIso]

@[simp] theorem windowFrameInverseLineIso_inv_app (M : P.FullSubcategory) :
    (windowFrameInverseLineIso P h σ t hw).inv.app M =
      (F).map ((B₀).counitIso.inv.app M) ≫
        (windowFrameLineIso P h σ t hw).hom.app ((B₀).inverse.obj M) := by
  simp [windowFrameInverseLineIso, -windowFrameLineIso_hom_app]

/-- The diagram underlying the inverse frame is the original diagram
twisted by the dual of its own window line. -/
@[expose, simps! hom inv] def windowFrameInverseIso (M : P.FullSubcategory) :
    ((B₀).inverse.obj M).1.left ≅ ((T).obj (Core.mk ((F).obj M).of.dual)).obj M := by
  let L := (F).obj M
  let e := tensorLineEquivalence L.of P (h L.of) (h L.of.dual)
  let a := (windowFrameInverseLineIso P h σ t hw).app M
  let N := ((B₀).inverse.obj M).1.left
  let i : ((T).obj L).obj N ≅ M :=
    ((T).mapIso a.symm).app N ≪≫ (B₀).counitIso.app M
  exact e.unitIso.app N ≪≫ e.inverse.mapIso
    (eqToIso (congrArg (fun G ↦ G.obj N) (tensorLines_obj P h L).symm) ≪≫ i) ≪≫
      eqToIso (congrArg (fun G ↦ G.obj M) (tensorLines_obj_dual P h L))

end AlgebraicGeometry.Scheme.Modules
