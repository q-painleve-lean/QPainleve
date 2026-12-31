/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid.Discrete
public import QPainleve.AlgebraicGeometry.Modules.Diagram.Invertible
public import TauCeti.CategoryTheory.Bicategory.Functor.Core
public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.CategoryTheory.Monoidal.Core

/-! # The unit line over a diagram of schemes -/

public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

local notation "P" => InvertibleSheaf.pullback

variable {J K : Type*} [Category* J] [Category* K] (X : J ⥤ Scheme.{u}) (Y : K ⥤ J)

local notation "D" => Pseudofunctor.core
  (Pseudofunctor.ObjectProperty.fullsubcategory (linesOn X))

open TauCeti.Stack

/-- Compatibility of the unit line with any representative of the identity. -/
theorem linesOn_ε_mapId' {i : LocallyDiscrete Jᵒᵖ} (f : i ⟶ i) (h : f = 𝟙 i) :
    (Core.isoMk (Functor.Monoidal.εIso (P (X.map f.as.unop)))).hom ≫
      ((D).mapId' f h).hom.toNatTrans.app
        (𝟙_ (Core (InvertibleSheaf (X.obj i.as.unop)))) = 𝟙 _ := by
  subst f
  rw [Pseudofunctor.mapId'_eq_mapId]
  apply Core.hom_ext
  change ε (P (X.map (𝟙 i.as.unop))) ≫
    (((D).mapId i).hom.toNatTrans.app
      (𝟙_ (Core (InvertibleSheaf (X.obj i.as.unop))))).iso.hom = 𝟙 _
  erw [Pseudofunctor.core_mapId_hom_app_iso_hom,
    linesOn_mapId_hom_app]
  generalize_proofs
  have h := X.map_id i.as.unop
  generalize X.map (𝟙 i.as.unop) = g at *
  subst g
  erw [eqToHom_refl, Category.id_comp, NatTrans.IsMonoidal.unit]
  rfl

/-- Compatibility of the unit line with any representative of a composite. -/
theorem linesOn_ε_mapComp' {i j k : LocallyDiscrete Jᵒᵖ} (a : i ⟶ j) (b : j ⟶ k)
    (c : i ⟶ k) (h : a ≫ b = c) :
    (Core.isoMk (Functor.Monoidal.εIso (P (X.map c.as.unop)))).hom ≫
      ((D).mapComp' a b c h).hom.toNatTrans.app
        (𝟙_ (Core (InvertibleSheaf (X.obj i.as.unop)))) =
      (Core.isoMk (Functor.Monoidal.εIso (P (X.map b.as.unop)))).hom ≫
        ((D).map b).toFunctor.map
          (Core.isoMk (Functor.Monoidal.εIso (P (X.map a.as.unop)))).hom := by
  subst c
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  apply Core.hom_ext
  change ε (P (X.map (b.as.unop ≫ a.as.unop))) ≫
    (((D).mapComp a b).hom.toNatTrans.app
      (𝟙_ (Core (InvertibleSheaf (X.obj i.as.unop))))).iso.hom =
    ε (P (X.map b.as.unop)) ≫ (P (X.map b.as.unop)).map (ε (P (X.map a.as.unop)))
  erw [Pseudofunctor.core_mapComp_hom_app_iso_hom,
    linesOn_mapComp_hom_app]
  erw [NatTrans.IsMonoidal.unit (τ := (InvertibleSheaf.pullbackCompIsoOfEq
    (X.map_comp b.as.unop a.as.unop).symm).inv), comp_ε]

-- Expose the point so its value is definitionally the tensor unit on every test scheme.
/-- The unit line defines a point of the line groupoids along any test diagram. -/
@[expose] def unitLine : terminal ⟶ Y.op.toPseudofunctor.comp (D) := by
  refine terminal.point
    (fun i ↦ 𝟙_ (Core (InvertibleSheaf (X.obj (Y.obj i.as.unop)))))
    (fun a ↦ Core.isoMk (Functor.Monoidal.εIso (P (X.map (Y.map a.as.unop))))) ?_ ?_
  · intro i
    rw [Pseudofunctor.comp_mapId_eq_mapId']
    exact linesOn_ε_mapId' X (Y.op.toPseudofunctor.map (𝟙 i))
      (CategoryTheory.obj_ext_of_isDiscrete (Y.op.toPseudofunctor.mapId i).hom)
  · intro i j k a b
    rw [Pseudofunctor.comp_mapComp_eq_mapComp']
    exact linesOn_ε_mapComp' X (Y.op.toPseudofunctor.map a) (Y.op.toPseudofunctor.map b)
      (Y.op.toPseudofunctor.map (a ≫ b))
      (CategoryTheory.obj_ext_of_isDiscrete (Y.op.toPseudofunctor.mapComp a b).hom).symm

@[simp] theorem unitLine_app_toFunctor (i : LocallyDiscrete Kᵒᵖ) :
    ((unitLine X Y).app i).toFunctor =
      (Functor.const _).obj (𝟙_ (Core (InvertibleSheaf (X.obj (Y.obj i.as.unop))))) := by
  unfold unitLine
  generalize_proofs
  erw [terminal.point_app_toFunctor]
  · rfl
  · assumption

@[simp] theorem unitLine_naturality_hom_app {i j : LocallyDiscrete Kᵒᵖ} (a : i ⟶ j)
    (x : (terminal (C := K)).obj i) :
    ((unitLine X Y).naturality a).hom.toNatTrans.app x =
      (Core.isoMk (Functor.Monoidal.εIso (P (X.map (Y.map a.as.unop))))).hom := by
  unfold unitLine
  generalize_proofs
  erw [terminal.point_naturality_hom_app]
  · rfl
  · assumption

@[simp] theorem unitLine_naturality_inv_app {i j : LocallyDiscrete Kᵒᵖ} (a : i ⟶ j)
    (x : (terminal (C := K)).obj i) :
    ((unitLine X Y).naturality a).inv.toNatTrans.app x =
      (Core.isoMk (Functor.Monoidal.εIso (P (X.map (Y.map a.as.unop))))).inv := by
  unfold unitLine
  generalize_proofs
  erw [terminal.point_naturality_inv_app]
  · rfl
  · assumption

end AlgebraicGeometry.Scheme.Modules
