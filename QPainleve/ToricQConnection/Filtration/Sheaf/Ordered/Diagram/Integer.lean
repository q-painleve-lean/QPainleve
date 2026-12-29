/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Select
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Window.Comparison
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.ObjectProperty

/-! # The integer stages of an ordered ray diagram -/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Mod (Labelled)
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v

namespace AlgebraicGeometry.Scheme.Modules.Filtration.RayDiagram

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{max u v}}
    (A : Pseudofunctor.MonoidFamily (overDiagram S)) {I : Type v} (n : I → ℕ)
    {X Y : LocallyDiscrete Cᵒᵖ}

/-- The labels of the integer steps, omitting the intermediate flag labels. -/
abbrev integerLabels (i : I) (k : ℤ) : RayIndex n × Unit := (.inl (i, k), ())

/-- A window on the selected integer labels ignores all intermediate flag steps. -/
@[simp] theorem window_select_integerLabels {Y : Scheme.{u}} {J : Type*}
    {m : J → ℕ} {R : Y.Modules} [MonObj R] (M : RayDiagram m R) (c : J → ℤ) :
    Mod.Labelled.window ((Mod.Labelled.select (integerLabels m)).obj M) c =
      ⨅ i, filtration M i (c i) := by
  rw [Mod.Labelled.window_eq_iInf]
  simp only [filtration_def, Mod.Labelled.select_obj_step]
  rfl

-- The step formula compares subobjects of the same ambient module,
-- and both comparisons have identity components. Their types use this reduction.
/-- Keep the entire integer filtration on each ray. Pullbacks on both
sides use images and the comparison is the identity. -/
@[expose] def integerSteps : A.labelled (RayIndex n) Unit ⟶ A.labelled I ℤ :=
  A.selectLabels.{max u v + 1, max u v, v, 0, v, 0} (integerLabels n)

@[simp] theorem integerSteps_app_toFunctor :
    ((integerSteps.{u,v} A n).app X).toFunctor =
      Labelled.select (A := (A.obj X).X) (integerLabels n) := by rfl

@[simp] theorem integerSteps_step (M : RayDiagram n (algebraAt A X.as.unop).X) (i : I) (k : ℤ) :
    (((integerSteps.{u,v} A n).app X).toFunctor.obj M).step i k =
      filtration M i k := (filtration_def _ _ _).symm

@[simp] theorem integerSteps_naturality_hom_app (f : X ⟶ Y)
    (M : RayDiagram n (algebraAt A X.as.unop).X) :
    ((integerSteps.{u,v} A n).naturality f).hom.toNatTrans.app M = 𝟙 _ :=
  A.selectLabels_naturality_hom_app.{max u v + 1, max u v, v, 0, v, 0} (integerLabels n) f M

@[simp] theorem integerSteps_naturality_inv_app (f : X ⟶ Y)
    (M : RayDiagram n (algebraAt A X.as.unop).X) :
    ((integerSteps.{u,v} A n).naturality f).inv.toNatTrans.app M = 𝟙 _ :=
  A.selectLabels_naturality_inv_app.{max u v + 1, max u v, v, 0, v, 0} (integerLabels n) f M

variable {A n} (P : (A.labelled (RayIndex n) Unit).ObjectProperty) [P.IsClosedUnderMapObj]
    (h : ∀ X : C, ∀ M : (labelledPropertyAt P X).FullSubcategory,
      Window 1 (fun i ↦ filtration M.obj i 0))

/-- Retain all isomorphisms of the original diagrams, now acting on the
integer steps with the common line at zero. -/
@[expose] def withLine :
    P.fullsubcategory ⟶ (windowProperty A (0 : I → ℤ) 1).fullsubcategory :=
  (windowProperty A (0 : I → ℤ) 1).lift (P.ι ≫ integerSteps.{u,v} A n) fun X M ↦ by
    apply (windowProperty_iff A (0 : I → ℤ) 1 _ _).mpr
    have H := h X.as.unop M
    simp only [filtration_def] at H
    exact H

@[simp] theorem withLine_obj (M : P.Obj X) :
    (((withLine.{u,v} P h).app X).toFunctor.obj M).obj =
      (Labelled.select (integerLabels n)).obj M.obj := by rfl

@[simp] theorem withLine_map {M N : P.Obj X} (a : M ⟶ N) :
    (((withLine.{u,v} P h).app X).toFunctor.map a).hom =
      (Labelled.select (integerLabels n)).map a.hom := by rfl

@[simp] theorem withLine_naturality_hom_app (f : X ⟶ Y) (M : P.Obj X) :
    ((withLine.{u,v} P h).naturality f).hom.toNatTrans.app M = 𝟙 _ := by rfl

@[simp] theorem withLine_naturality_inv_app (f : X ⟶ Y) (M : P.Obj X) :
    ((withLine.{u,v} P h).naturality f).inv.toNatTrans.app M = 𝟙 _ := by rfl

end AlgebraicGeometry.Scheme.Modules.Filtration.RayDiagram
