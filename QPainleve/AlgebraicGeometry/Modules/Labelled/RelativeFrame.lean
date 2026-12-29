/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Diagram.LineFrame
public import QPainleve.AlgebraicGeometry.Modules.Labelled.Tensor.Subfamily
public import QPainleve.AlgebraicGeometry.Modules.Labelled.Window.Frame
import QPainleve.CategoryTheory.Comma.StructuredArrow

/-! # The relative frame equivalence for a line-valued window -/

public noncomputable section

open CategoryTheory Bicategory MonoidalCategory Mod.Labelled Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules.Filtration Pseudofunctor
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe v w

namespace CategoryTheory.Pseudofunctor.ObjectProperty

variable {J : Type*} [Category* J] {X : J ⥤ Scheme.{max v w}}
    {A : MonoidFamily (overDiagram X)} {I : Type v} {G : Type w}
    (P : (A.labelled I G).ObjectProperty) [P.IsClosedUnderMapObj]
    (h : ∀ (i : J) (L : InvertibleSheaf (X.obj i))
      (M : Mod.Labelled I G (algebraAt A i).X), labelledPropertyAt P i M →
        labelledPropertyAt P i ((tensorBy L.obj).obj M))
    (L : P.fullsubcategory ⟶ (linesOn X).fullsubcategory.core)
    {R B : Type*} (σ : R → B → I × G) (t : R → B)
    (hw : ∀ i : J, ∀ M : (labelledPropertyAt P i).FullSubcategory,
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (X.obj i)
        ((windowFunctor t).obj ((Mod.Labelled.select σ).obj M.obj)))
    (e : ∀ i : J, (L.app ⟨op i⟩).toFunctor ≅ (labelledPropertyAt P i).windowLine σ t (hw i))
    [P.IsClosedUnderIsomorphisms]

local notation "𝓛" => Pseudofunctor.core (Pseudofunctor.ObjectProperty.fullsubcategory (linesOn X))

/-- The window trivialization and an arbitrary line reconstruct the full family. -/
def windowFrameSplitting :
    Bicategory.Equivalence (pointwiseProd (lineFrames L) (𝓛)) P.fullsubcategory := by
  refine TauCeti.Stack.frames.equivalence.{max v w + 1, max v w} L (unitLine X)
      (P.tensorLines h) ?_
  rintro ⟨⟨i⟩⟩
  rw [tensorLines_app_toFunctor, unitLine_app_obj]
  have : (labelledPropertyAt P i).IsClosedUnderIsomorphisms :=
    inferInstanceAs ((P.prop ⟨op i⟩).IsClosedUnderIsomorphisms)
  have H := (CategoryTheory.ObjectProperty.windowFrameEquivalence (labelledPropertyAt P i)
    (h i) σ t (hw i)).isEquivalence_functor
  rw [CategoryTheory.ObjectProperty.windowFrameEquivalence_functor,
    CategoryTheory.Functor.tensorAction_def] at H
  apply CostructuredArrow.isEquivalence_proj_prod_comp_of_iso (e i)
  exact H

local notation "E" => windowFrameSplitting P h L σ t hw e

/-- The forward transformation forgets the frame and tensors with the supplied line. -/
@[simp] theorem windowFrameSplitting_hom :
    (E).hom = TauCeti.Stack.frames.act.{max v w + 1, max v w} L (unitLine X)
      (P.tensorLines h) := by
  unfold windowFrameSplitting
  exact TauCeti.Stack.frames.equivalence_hom _ _ _ _

/-- Recover the underlying labelled object by tensoring on the right. -/
@[simp↓] theorem windowFrameSplitting_hom_obj (i : J)
    (M : (lineFrames L).obj ⟨op i⟩) (K : Core (InvertibleSheaf (X.obj i))) :
    (((E).hom.app ⟨op i⟩).toFunctor.obj (M, K)).obj =
      (tensorBy (A := (algebraAt A i).X) K.of.obj).obj M.fst.obj := by
  rw [windowFrameSplitting_hom, TauCeti.Stack.frames.act_app_toFunctor, Functor.comp_obj]
  exact tensorLines_app_obj_obj P h i (M.fst, K)

private def windowFrameFiberEquivalence (i : J) :
    CategoryTheory.Equivalence ((lineFrames L).obj ⟨op i⟩)
      (CategoryTheory.ObjectProperty.WindowFrame (labelledPropertyAt P i) σ t (hw i)) := by
  let F : (labelledPropertyAt P i).FullSubcategory ⥤ Core (InvertibleSheaf (X.obj i)) :=
    (L.app ⟨op i⟩).toFunctor
  let d : Core (InvertibleSheaf (X.obj i)) :=
    ((unitLine X).app ⟨op i⟩).toFunctor.obj default
  let u : d = 𝟙_ (Core (InvertibleSheaf (X.obj i))) := unitLine_app_obj X ⟨op i⟩ default
  let a := TauCeti.Stack.frames.fiberEquivalence.{max v w + 1, max v w}
    L (unitLine X) ⟨op i⟩
  let b := CostructuredArrow.mapIso (S := F) (eqToIso u)
  let c := CostructuredArrow.mapNatIso (T := 𝟙_ (Core (InvertibleSheaf (X.obj i))))
    (show F ≅ (labelledPropertyAt P i).windowLine σ t (hw i) from e i)
  exact a.trans (b.trans c)

/-- Express a frame of the relative line functor as a frame of the window
on the same fibre by transporting the target and the window identification. -/
def windowFrameFiberFunctor (i : J) :
    (lineFrames L).obj ⟨op i⟩ ⥤
      CategoryTheory.ObjectProperty.WindowFrame (labelledPropertyAt P i) σ t (hw i) := by
  exact (windowFrameFiberEquivalence P L σ t hw e i).functor

variable (i : J)

section
omit [P.IsClosedUnderIsomorphisms]

local notation "V" => windowFrameFiberFunctor P L σ t hw e i

instance : (V).IsEquivalence :=
  (windowFrameFiberEquivalence P L σ t hw e i).isEquivalence_functor

/-- Transporting a frame preserves its underlying labelled object. -/
@[simp] theorem windowFrameFiberFunctor_obj_left (M : (lineFrames L).obj ⟨op i⟩) :
    ((V).obj M).left = M.fst :=
  TauCeti.Stack.frames.fiberEquivalence_functor_obj_left.{max v w + 1, max v w}
    L (unitLine X) ⟨op i⟩ M

/-- The window trivialization compares the window with the chosen line,
then uses the given frame and identifies its target with the unit. -/
@[simp] theorem windowFrameFiberFunctor_obj_hom (M : (lineFrames L).obj ⟨op i⟩) :
    ((V).obj M).hom =
      eqToHom (congrArg ((labelledPropertyAt P i).windowLine σ t (hw i)).obj
        (windowFrameFiberFunctor_obj_left P L σ t hw e i M)) ≫
      (e i).inv.app M.fst ≫ M.iso.hom ≫ eqToHom (unitLine_app_obj X ⟨op i⟩ M.snd) := by
  have h := lineFrames.fiberEquivalence_functor_obj_hom L ⟨op i⟩ M
  have hu := (reassoc_of% h) (eqToHom (unitLine_app_obj X ⟨op i⟩ default))
  erw [eqToHom_trans] at hu
  have p := TauCeti.Stack.frames.fiberEquivalence_functor_obj_left.{max v w + 1, max v w}
    L (unitLine X) ⟨op i⟩ M
  exact (congrArg ((e i).inv.app _ ≫ ·) hu).trans
    (eqToHom_naturality_assoc (e i).inv.app p
      (M.iso.hom ≫ eqToHom (unitLine_app_obj X ⟨op i⟩ M.snd)))

/-- Transporting a frame morphism preserves its underlying map. -/
@[simp] theorem windowFrameFiberFunctor_map_left {M N : (lineFrames L).obj ⟨op i⟩}
    (f : M ⟶ N) :
    ((V).map f).left =
      eqToHom (windowFrameFiberFunctor_obj_left P L σ t hw e i M) ≫ f.fst ≫
        eqToHom (windowFrameFiberFunctor_obj_left P L σ t hw e i N).symm :=
  TauCeti.Stack.frames.fiberEquivalence_functor_map_left.{max v w + 1, max v w}
    L (unitLine X) ⟨op i⟩ f

end

local instance : (labelledPropertyAt P i).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((P.prop ⟨op i⟩).IsClosedUnderIsomorphisms)

local notation "D" => CategoryTheory.Functor.prod (windowFrameFiberFunctor P L σ t hw e i)
  (𝟭 (Core (InvertibleSheaf (X.obj i))))
local notation "W" => CategoryTheory.ObjectProperty.windowFrameEquivalence (labelledPropertyAt P i)
  (h i) σ t (hw i)
local notation "F" => Cat.Hom.toFunctor (StrongTrans.app L (LocallyDiscrete.mk (op i)))

/-- On each fibre, splitting is the window equivalence after transport of the frame. -/
theorem windowFrameSplitting_hom_app_toFunctor :
    ((E).hom.app ⟨op i⟩).toFunctor = D ⋙ (W).functor := by
  rw [windowFrameSplitting_hom, TauCeti.Stack.frames.act_app_toFunctor_eq_comp,
    tensorLines_app_toFunctor, CategoryTheory.ObjectProperty.windowFrameEquivalence_functor,
    CategoryTheory.Functor.tensorAction_def]
  rfl

local notation "hD" => windowFrameSplitting_hom_app_toFunctor P h L σ t hw e i
local notation "wL" => CategoryTheory.ObjectProperty.windowFrameLineIso (labelledPropertyAt P i)
  (h i) σ t (hw i)

/-- The line of a reconstructed family is the supplied line on the fibre. -/
def windowFrameSplittingLineIso :
    ((E).hom.app ⟨op i⟩).toFunctor ⋙ F ≅ CategoryTheory.Prod.snd _ _ :=
  CategoryTheory.Functor.isoWhiskerRight (eqToIso hD) F ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (D ⋙ (W).functor) (e i) ≪≫
    CategoryTheory.Functor.isoWhiskerLeft D wL

local notation "λ₀" => windowFrameSplittingLineIso P h L σ t hw e i

@[simp] theorem windowFrameSplittingLineIso_hom_app
    (Z : (lineFrames L).obj ⟨op i⟩ × Core (InvertibleSheaf (X.obj i))) :
    (λ₀).hom.app Z =
      (F).map ((eqToHom hD).app Z) ≫ (e i).hom.app ((D ⋙ (W).functor).obj Z) ≫
        (wL).hom.app ((D).obj Z) := by rfl

@[simp] theorem windowFrameSplittingLineIso_inv_app
    (Z : (lineFrames L).obj ⟨op i⟩ × Core (InvertibleSheaf (X.obj i))) :
    (λ₀).inv.app Z =
      ((wL).inv.app ((D).obj Z) ≫ (e i).inv.app ((D ⋙ (W).functor).obj Z)) ≫
        (F).map ((eqToHom (hD).symm).app Z) := by rfl

/-- The line coordinate of the inverse splitting recovers the specified window
naturally on each fibre. -/
def windowFrameSplittingInverseLineIso :
    ((E).inv.app ⟨op i⟩).toFunctor ⋙ CategoryTheory.Prod.snd _ _ ≅
      (L.app ⟨op i⟩).toFunctor :=
  Iso.inverseCompIso (G := (E).appEquivalence ⟨op i⟩) (λ₀).symm

local notation "μ₀" => windowFrameSplittingInverseLineIso P h L σ t hw e i

@[simp] theorem windowFrameSplittingInverseLineIso_hom_app
    (M : (labelledPropertyAt P i).FullSubcategory) :
    (μ₀).hom.app M = (λ₀).inv.app (((E).inv.app ⟨op i⟩).toFunctor.obj M) ≫
      (F).map (((E).appEquivalence ⟨op i⟩).counitIso.hom.app M) :=
  Iso.inverseCompIso_hom_app (G := (E).appEquivalence ⟨op i⟩) (λ₀).symm M

@[simp] theorem windowFrameSplittingInverseLineIso_inv_app
    (M : (labelledPropertyAt P i).FullSubcategory) :
    (μ₀).inv.app M = (F).map (((E).appEquivalence ⟨op i⟩).counitIso.inv.app M) ≫
      (λ₀).hom.app (((E).inv.app ⟨op i⟩).toFunctor.obj M) :=
  Iso.inverseCompIso_inv_app (G := (E).appEquivalence ⟨op i⟩) (λ₀).symm M

local notation "π₂" => pointwiseProd.snd (lineFrames L) (𝓛)
local notation "U" => pointwiseProd (lineFrames L) (𝓛)

/-- The forward line comparison at a base object, with the second projection
written as a strong transformation. -/
def windowFrameSplittingLineApp (j : LocallyDiscrete Jᵒᵖ) :
    ((E).hom ≫ L).app j ≅ (π₂).app j :=
  Cat.Hom.isoMk (windowFrameSplittingLineIso P h L σ t hw e j.as.unop ≪≫
    eqToIso (pointwiseProd.snd_app_toFunctor (lineFrames L) (𝓛) j).symm)

theorem windowFrameSplittingLineApp_toNatIso (j : LocallyDiscrete Jᵒᵖ) :
    Cat.Hom.toNatIso (windowFrameSplittingLineApp P h L σ t hw e j) =
      windowFrameSplittingLineIso P h L σ t hw e j.as.unop ≪≫
        eqToIso (pointwiseProd.snd_app_toFunctor (lineFrames L) (𝓛) j).symm := (rfl)

local notation "δ" => windowFrameSplittingLineApp P h L σ t hw e

@[simp] theorem windowFrameSplittingLineApp_hom_toNatTrans_app (j : LocallyDiscrete Jᵒᵖ)
    (Z : (U).obj j) :
    (δ j).hom.toNatTrans.app Z =
      (windowFrameSplittingLineIso P h L σ t hw e j.as.unop).hom.app Z ≫
        (eqToHom (pointwiseProd.snd_app_toFunctor (lineFrames L) (𝓛) j).symm).app Z := by rfl

@[simp] theorem windowFrameSplittingLineApp_inv_toNatTrans_app (j : LocallyDiscrete Jᵒᵖ)
    (Z : (U).obj j) :
    (δ j).inv.toNatTrans.app Z =
      (eqToHom (pointwiseProd.snd_app_toFunctor (lineFrames L) (𝓛) j)).app Z ≫
        (windowFrameSplittingLineIso P h L σ t hw e j.as.unop).inv.app Z := by rfl

/-- The window tensor comparison intertwines the two pullback constraints. -/
abbrev WindowFrameLineCompatible : Prop :=
  ∀ {a b : LocallyDiscrete Jᵒᵖ} (f : a ⟶ b),
    (U).map f ◁ (δ b).hom ≫ ((π₂).naturality f).hom =
      (((E).hom ≫ L).naturality f).hom ≫ (δ a).hom ▷ (𝓛).map f

variable (hc : WindowFrameLineCompatible P h L σ t hw e)

/-- When the fibrewise line comparisons commute with pullback, reconstruction
identifies the line transformation with the second projection over the base. -/
def windowFrameSplittingLineModification : (E).hom ≫ L ≅ π₂ :=
  StrongTrans.isoMk δ (fun f ↦ hc f)

local notation "Δ" => windowFrameSplittingLineModification P h L σ t hw e hc

@[simp] theorem windowFrameSplittingLineModification_hom_app (j : LocallyDiscrete Jᵒᵖ) :
    (Δ).hom.as.app j = (δ j).hom := (rfl)

@[simp] theorem windowFrameSplittingLineModification_inv_app (j : LocallyDiscrete Jᵒᵖ) :
    (Δ).inv.as.app j = (δ j).inv := (rfl)

/-- The inverse splitting recovers the original line transformation by the
counit, with no additional pullback compatibility hypothesis. -/
def windowFrameSplittingInverseLineModification : (E).inv ≫ π₂ ≅ L :=
  Bicategory.whiskerLeftIso (E).inv (Δ).symm ≪≫
    (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (E).counit L ≪≫ Bicategory.leftUnitor L

local notation "Δ'" => windowFrameSplittingInverseLineModification P h L σ t hw e hc

theorem windowFrameSplittingInverseLineModification_hom :
    (Δ').hom = (E).inv ◁ (Δ).inv ≫ (Bicategory.associator _ _ _).inv ≫
      (E).counit.hom ▷ L ≫ (Bicategory.leftUnitor L).hom := (rfl)

theorem windowFrameSplittingInverseLineModification_inv :
    (Δ').inv = ((Bicategory.leftUnitor L).inv ≫ (E).counit.inv ▷ L) ≫
      (Bicategory.associator _ _ _).hom ≫ (E).inv ◁ (Δ).hom := by
  simp only [windowFrameSplittingInverseLineModification, Iso.trans_inv, Iso.symm_inv,
    Bicategory.whiskerRightIso_inv, Bicategory.whiskerLeftIso_inv, Category.assoc]

end CategoryTheory.Pseudofunctor.ObjectProperty
