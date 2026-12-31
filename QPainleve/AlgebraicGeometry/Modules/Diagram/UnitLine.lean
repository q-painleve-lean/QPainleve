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

/-- The pulled-back unit comparison cancels the identity comparison after transport. -/
theorem unitLine_id {S : Scheme.{u}} {f : S ⟶ S} (h : f = 𝟙 S) :
    ε (P f) ≫ eqToHom (congrArg (fun g ↦ (P g).obj (𝟙_ _)) h) ≫
      (InvertibleSheaf.pullbackId S).hom.app (𝟙_ _) = 𝟙 _ := by
  subst f
  rw [eqToHom_refl, Category.id_comp, NatTrans.IsMonoidal.unit]
  rfl

/-- Pullback along a composite acts on the unit by the two successive comparisons. -/
theorem unitLine_comp {S T U : Scheme.{u}} {f : S ⟶ T} {g : T ⟶ U} {h : S ⟶ U}
    (w : f ≫ g = h) :
    ε (P h) ≫ (InvertibleSheaf.pullbackCompIsoOfEq w).inv.app (𝟙_ _) =
      ε (P f) ≫ (P f).map (ε (P g)) := by
  subst h
  rw [InvertibleSheaf.pullbackCompIsoOfEq_inv_app, eqToHom_refl, Category.id_comp,
    NatTrans.IsMonoidal.unit, comp_ε]

variable {J : Type*} [Category* J] (X : J ⥤ Scheme.{u})

/-- The tensor unit in each fibre, with its canonical pullback comparisons. -/
def unitLine : TauCeti.Stack.terminal ⟶ (linesOn X).fullsubcategory.core := by
  refine TauCeti.Stack.terminal.point
    (fun i ↦ 𝟙_ (Core (InvertibleSheaf (X.obj i.as.unop))))
    (fun a ↦ Core.isoMk (Functor.Monoidal.εIso (P (X.map a.as.unop)))) ?_ ?_
  · intro i
    apply Core.hom_ext
    change ε (P (X.map (𝟙 i.as.unop))) ≫
      (((linesOn X).fullsubcategory.core.mapId i).hom.toNatTrans.app
        (𝟙_ (Core (InvertibleSheaf (X.obj i.as.unop))))).iso.hom = 𝟙 _
    erw [Pseudofunctor.core_mapId_hom_app_iso_hom]
    erw [linesOn_mapId_hom_app]
    exact unitLine_id (X.map_id i.as.unop)
  · intro i j k a b
    apply Core.hom_ext
    change ε (P (X.map (b.as.unop ≫ a.as.unop))) ≫
      (((linesOn X).fullsubcategory.core.mapComp a b).hom.toNatTrans.app
        (𝟙_ (Core (InvertibleSheaf (X.obj i.as.unop))))).iso.hom =
      ε (P (X.map b.as.unop)) ≫ (P (X.map b.as.unop)).map (ε (P (X.map a.as.unop)))
    erw [Pseudofunctor.core_mapComp_hom_app_iso_hom]
    erw [linesOn_mapComp_hom_app]
    exact unitLine_comp (X.map_comp b.as.unop a.as.unop).symm

/-- The component at a scheme is constant at its unit line. -/
@[simp] theorem unitLine_app_toFunctor (i : LocallyDiscrete Jᵒᵖ) :
    ((unitLine X).app i).toFunctor =
      (Functor.const _).obj (𝟙_ (Core (InvertibleSheaf (X.obj i.as.unop)))) := by rfl

/-- The value of the unit section at any object of the terminal fibre. -/
theorem unitLine_app_obj (i : LocallyDiscrete Jᵒᵖ)
    (x : (TauCeti.Stack.terminal (C := J)).obj i) :
    ((unitLine X).app i).toFunctor.obj x =
      𝟙_ (Core (InvertibleSheaf (X.obj i.as.unop))) := by
  rw [unitLine_app_toFunctor]
  rfl

local notation "𝓛" => Pseudofunctor.core (Pseudofunctor.ObjectProperty.fullsubcategory (linesOn X))

/-- Pullback carries the unit line by its monoidal unit comparison. -/
@[simp] theorem unitLine_naturality_hom_app {i j : LocallyDiscrete Jᵒᵖ} (a : i ⟶ j)
    (x : (TauCeti.Stack.terminal (C := J)).obj i) :
    ((unitLine X).naturality a).hom.toNatTrans.app x =
      eqToHom (unitLine_app_obj X j ((TauCeti.Stack.terminal.map a).toFunctor.obj x)) ≫
        (Core.isoMk (Functor.Monoidal.εIso (P (X.map a.as.unop)))).hom ≫
        eqToHom (congrArg ((𝓛).map a).toFunctor.obj (unitLine_app_obj X i x).symm) := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

/-- The inverse comparison from the pulled-back unit line. -/
@[simp] theorem unitLine_naturality_inv_app {i j : LocallyDiscrete Jᵒᵖ} (a : i ⟶ j)
    (x : (TauCeti.Stack.terminal (C := J)).obj i) :
    ((unitLine X).naturality a).inv.toNatTrans.app x =
      eqToHom (congrArg ((𝓛).map a).toFunctor.obj (unitLine_app_obj X i x)) ≫
        (Core.isoMk (Functor.Monoidal.εIso (P (X.map a.as.unop)))).inv ≫
        eqToHom (unitLine_app_obj X j ((TauCeti.Stack.terminal.map a).toFunctor.obj x)).symm := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

end AlgebraicGeometry.Scheme.Modules
