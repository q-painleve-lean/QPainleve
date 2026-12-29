/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Tensor.Basic
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Window.Functor
import all QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Window.Basic
import QPainleve.CategoryTheory.Subobject.Inf.Equivalence

/-! # Tensoring commutes with the intersection of labelled steps -/

public noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Obj

universe v

namespace CategoryTheory.Mod.Labelled

variable {C : Type*} [Category.{v} C] [MonoidalCategory C] [HasImages C]
    {I G : Type*} {A : C} [MonObj A]

local notation "F" => Mod.Labelled I G A
local notation "R" => MonoidalCategory.tensorRight

variable [WellPowered.{v} C] [HasWidePullbacks.{v} C]
    (t : I → G) (L : C) [(R L).IsEquivalence]

section

variable {J : Type*} (p : J → I) (q : J → G)

/-- Tensoring by an invertible factor preserves a common intersection
of any selected steps, even if labels repeat or are omitted. -/
theorem tensorBy_iInf_step (M : F) :
    (⨅ j, ((tensorBy L).obj M).step (p j) (q j)) =
      Subobject.mk ((R L).map (⨅ j, M.step (p j) (q j)).arrow) := by
  change (⨅ j, imageSubobject ((R L).map (M.step (p j) (q j)).arrow)) = _
  simp only [imageSubobject_mono]
  exact (Functor.mk_map_iInf_arrow_of_equivalence.{v, v} (R L)
    (fun j ↦ M.step (p j) (q j))).symm

/-- Compare the tensor product of selected steps' intersection with the
intersection of their twists. -/
def iInfStepTensorIso (M : F) :
    (R L).obj (⨅ j, M.step (p j) (q j) : Subobject M.W.X) ≅
      (⨅ j, ((tensorBy L).obj M).step (p j) (q j) :
        Subobject ((tensorBy L).obj M).W.X) :=
  Subobject.isoOfMkEq ((R L).map (⨅ j, M.step (p j) (q j)).arrow) _
    (tensorBy_iInf_step L p q M).symm

@[reassoc (attr := simp)] theorem iInfStepTensorIso_hom_arrow (M : F) :
    (iInfStepTensorIso L p q M).hom ≫ (⨅ j, ((tensorBy L).obj M).step (p j) (q j)).arrow =
      (⨅ j, M.step (p j) (q j)).arrow ▷ L :=
  Subobject.ofMkLE_arrow (tensorBy_iInf_step L p q M).ge

@[reassoc (attr := simp)] theorem iInfStepTensorIso_inv_arrow (M : F) :
    (iInfStepTensorIso L p q M).inv ≫ (⨅ j, M.step (p j) (q j)).arrow ▷ L =
      (⨅ j, ((tensorBy L).obj M).step (p j) (q j)).arrow := by
  erw [← iInfStepTensorIso_hom_arrow, Iso.inv_hom_id_assoc]

end

/-- An invertible tensor factor preserves the recomputed window, even
for an infinite set of labels. -/
theorem tensorBy_window (M : F) :
    window ((tensorBy L).obj M) t = Subobject.mk ((R L).map (window M t).arrow) := by
  rw [window_eq_iInf, window_eq_iInf]
  exact tensorBy_iInf_step L _root_.id t M

/-- Identify the tensor product of the window with the window of
the tensor product by its inclusion into the ambient module. -/
def windowTensorIso (M : F) :
    (window M t : C) ⊗ L ≅ (window ((tensorBy L).obj M) t : C) :=
  iInfStepTensorIso L _root_.id t M

@[reassoc (attr := simp)] theorem windowTensorIso_hom_arrow (M : F) :
    (windowTensorIso t L M).hom ≫ (window ((tensorBy L).obj M) t).arrow =
      (window M t).arrow ▷ L :=
  iInfStepTensorIso_hom_arrow L _root_.id t M

@[reassoc (attr := simp)] theorem windowTensorIso_inv_arrow (M : F) :
    (windowTensorIso t L M).inv ≫ (window M t).arrow ▷ L =
      (window ((tensorBy L).obj M) t).arrow :=
  iInfStepTensorIso_inv_arrow L _root_.id t M

/-- The window comparison is natural in isomorphisms of labelled modules. -/
@[reassoc] theorem windowTensorIso_naturality {M N : F} (a : M ⟶ N) :
    (windowIso t a).hom ▷ L ≫ (windowTensorIso t L N).hom =
      (windowTensorIso t L M).hom ≫ (windowIso t ((tensorBy L).map a)).hom := by
  apply (cancel_mono (window ((tensorBy L).obj N) t).arrow).mp
  erw [Category.assoc, windowTensorIso_hom_arrow, Category.assoc, windowIso_hom_arrow,
    windowTensorIso_hom_arrow_assoc, ← comp_whiskerRight, windowIso_hom_arrow, comp_whiskerRight]
  rfl

/-- A change of tensor factor acts on the window by the same change
on the right factor. -/
@[reassoc] theorem windowTensorIso_naturality_right {K : C} [(R K).IsEquivalence]
    (e : L ≅ K) (M : F) :
    (window M t : C) ◁ e.hom ≫ (windowTensorIso t K M).hom =
      (windowTensorIso t L M).hom ≫ (windowIso t ((tensorByIso e).hom.app M)).hom := by
  apply (cancel_mono (window ((tensorBy K).obj M) t).arrow).mp
  erw [Category.assoc, windowTensorIso_hom_arrow, Category.assoc, windowIso_hom_arrow,
    windowTensorIso_hom_arrow_assoc, whisker_exchange, tensorByIso_hom_app_iso]
  rfl

/-- Window evaluation intertwines tensoring labelled modules with
tensoring their intersections. -/
def windowFunctorTensorIso : windowFunctor (A := A) t ⋙ R L ≅ tensorBy L ⋙ windowFunctor t := by
  refine NatIso.ofComponents (fun M ↦ (R L).mapIso (eqToIso (windowFunctor_obj t M)) ≪≫
    windowTensorIso t L M ≪≫ (eqToIso (windowFunctor_obj t ((tensorBy L).obj M))).symm) ?_
  intro M N a
  simp only [Functor.comp_map, windowFunctor_map, Functor.map_comp, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom, eqToIso.inv, Category.assoc,
    eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  erw [windowTensorIso_naturality_assoc]

@[simp] theorem windowFunctorTensorIso_hom_app (M : F) :
    (windowFunctorTensorIso t L).hom.app M =
      (R L).map (eqToHom (windowFunctor_obj t M)) ≫
        (windowTensorIso t L M).hom ≫ eqToHom (windowFunctor_obj t ((tensorBy L).obj M)).symm := by
  rfl

@[simp] theorem windowFunctorTensorIso_inv_app (M : F) :
    (windowFunctorTensorIso t L).inv.app M =
      eqToHom (windowFunctor_obj t ((tensorBy L).obj M)) ≫
        (windowTensorIso t L M).inv ≫ (R L).map (eqToHom (windowFunctor_obj t M).symm) := by
  simp only [windowFunctorTensorIso, NatIso.ofComponents_inv_app, Iso.trans_inv,
    Iso.symm_inv, eqToIso.hom, Functor.mapIso_inv, eqToIso.inv, Category.assoc]

/-- The window functor comparison is natural in isomorphisms of the tensor factor. -/
@[reassoc] theorem windowFunctorTensorIso_naturality_right {K : C} [(R K).IsEquivalence]
    (e : L ≅ K) (M : F) :
    (windowFunctor t).obj M ◁ e.hom ≫ (windowFunctorTensorIso t K).hom.app M =
      (windowFunctorTensorIso t L).hom.app M ≫
        (windowFunctor t).map ((tensorByIso e).hom.app M) := by
  rw [windowFunctor_map, windowFunctorTensorIso_hom_app, windowFunctorTensorIso_hom_app,
    Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  erw [whisker_exchange_assoc, windowTensorIso_naturality_right_assoc]
  rfl

end CategoryTheory.Mod.Labelled
