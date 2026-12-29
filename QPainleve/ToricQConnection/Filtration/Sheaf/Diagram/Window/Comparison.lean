/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Window.BaseChange
public import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.Transitions

/-! # Naturality of nonzero windows under a change of base -/

public noncomputable section

open CategoryTheory.Mod.Labelled.Restricted

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Diagram

open Filtered

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I : Type*} {D : Type*} [Fintype I]
    (E : Diagram A I D) (w : D → I → ℤ) (d : I → ℤ) (e : ℤ)
    (t : I → ℤ) (ht : e - t ⬝ᵥ d ≠ 0) {X Y : C}

scoped instance (X : LocallyDiscrete Cᵒᵖ) : WellPowered.{u} ((overDiagram S).obj X) :=
  inferInstanceAs (WellPowered.{u} (S.obj X.as.unop).Modules)

scoped instance (X : LocallyDiscrete Cᵒᵖ) : Limits.HasWidePullbacks.{u} ((overDiagram S).obj X) :=
  inferInstanceAs (Limits.HasWidePullbacks.{u} (S.obj X.as.unop).Modules)

local notation "H" => overDiagram S
local notation "O" X:arg => LocallyDiscrete.mk (op X)
local notation "B" => E.baseChange w d e

/-- The window inclusion of nonzero Euler characteristic remains injective
after any transition in the diagram. -/
theorem mono_window (M : E.Fibre w d e Y) (f : X ⟶ Y) (h : e - t ⬝ᵥ d ≠ 0) :
    Mono (((H).map f.op.toLoc).toFunctor.map (window M t).arrow) := by
  erw [window_eq_iInf]
  exact (allWindows_iff.mp (filteredAt_iff.mp M.property).2 t).injective_of_ne_zero h (S.map f)

include ht in
/-- For nonzero Euler characteristic, the reindexed steps intersect in the pulled window. -/
theorem window_baseChange (f : X ⟶ Y) (M : E.Fibre w d e Y) :
    window ((B f).obj M) t = pulled (S.map f) (window M t) := by
  erw [window_eq_iInf, window_eq_iInf]
  refine Eq.trans (iInf_congr fun i ↦ E.baseChange_step w d e f M i (t i)) ?_
  exact ((allWindows_iff.mp (filteredAt_iff.mp M.property).2 t).comparison_of_ne_zero ht
    (S.map f)).symm

/-- Identify a nonzero window recomputed after base change with the
pullback of the window on the original scheme. -/
def windowBaseChange (f : X ⟶ Y) (M : E.Fibre w d e Y) :
    (window ((B f).obj M) t : (H).obj (O X)) ≅
      ((H).map f.op.toLoc).toFunctor.obj (window M t) :=
  Subobject.isoOfEq _ _ (E.window_baseChange w d e t ht f M) ≪≫
    (pulledIso (S.map f) (window M t) (E.mono_window w d e t M f ht)).symm

local notation "T₀" => E.windowBaseChange w d e t ht

@[reassoc (attr := simp)]
theorem windowBaseChange_inv_arrow (f : X ⟶ Y) (M : E.Fibre w d e Y) :
    (T₀ f M).inv ≫ (window ((B f).obj M) t).arrow =
      ((H).map f.op.toLoc).toFunctor.map (window M t).arrow := by
  erw [windowBaseChange, Iso.trans_inv, Category.assoc, Subobject.isoOfEq, Subobject.ofLE_arrow,
    Iso.symm_inv, pulledIso_hom_arrow]
  rfl

@[reassoc (attr := simp)]
theorem windowBaseChange_hom_arrow (f : X ⟶ Y) (M : E.Fibre w d e Y) :
    (T₀ f M).hom ≫ ((H).map f.op.toLoc).toFunctor.map (window M t).arrow =
      (window ((B f).obj M) t).arrow := by
  symm
  exact ((T₀ f M).inv_comp_eq).mp (E.windowBaseChange_inv_arrow w d e t ht f M)

@[reassoc] theorem windowBaseChange_naturality (f : X ⟶ Y) {M N : E.Fibre w d e Y} (g : M ⟶ N) :
    (Mod.Labelled.windowIso t ((B f).map g).hom).hom ≫ (T₀ f N).hom =
      (T₀ f M).hom ≫ ((H).map f.op.toLoc).toFunctor.map (Mod.Labelled.windowIso t g.hom).hom := by
  let _ := E.mono_window w d e t N f ht
  apply (cancel_mono (((H).map f.op.toLoc).toFunctor.map (window N t).arrow)).mp
  erw [Category.assoc, windowBaseChange_hom_arrow, Mod.Labelled.windowIso_hom_arrow,
    Category.assoc, ← Functor.map_comp, Mod.Labelled.windowIso_hom_arrow, Functor.map_comp,
    windowBaseChange_hom_arrow_assoc]
  rfl

/-- The window functor between the fibres of the filtered and ambient diagrams. -/
abbrev windowOnFibre (X : C) : E.Fibre w d e X ⥤ (H).obj (O X) := windowFunctor t

/-- The window comparison is natural in isomorphisms of filtered modules. -/
def windowNaturality (f : X ⟶ Y) :
    B f ⋙ E.windowOnFibre w d e t X ≅
      E.windowOnFibre w d e t Y ⋙ ((H).map f.op.toLoc).toFunctor :=
  NatIso.ofComponents (fun M ↦ eqToIso (windowFunctor_obj t ((B f).obj M)) ≪≫
      E.windowBaseChange w d e t ht f M ≪≫
        ((H).map f.op.toLoc).toFunctor.mapIso (eqToIso (windowFunctor_obj t M).symm))
    fun {M N} a ↦ by
      erw [Functor.comp_map, windowFunctor_map,
        Functor.comp_map, windowFunctor_map]
      simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, windowBaseChange_naturality_assoc, ← Functor.map_comp]

@[simp] theorem windowNaturality_hom_app (f : X ⟶ Y) (M : E.Fibre w d e Y) :
    (E.windowNaturality w d e t ht f).hom.app M =
      eqToHom (windowFunctor_obj t ((B f).obj M)) ≫
        (E.windowBaseChange w d e t ht f M).hom ≫
          ((H).map f.op.toLoc).toFunctor.map (eqToHom (windowFunctor_obj t M).symm) := by rfl

@[simp] theorem windowNaturality_inv_app (f : X ⟶ Y) (M : E.Fibre w d e Y) :
    (E.windowNaturality w d e t ht f).inv.app M =
      ((H).map f.op.toLoc).toFunctor.map (eqToHom (windowFunctor_obj t M)) ≫
        (E.windowBaseChange w d e t ht f M).inv ≫
          eqToHom (windowFunctor_obj t ((B f).obj M)).symm := by
  simp [windowNaturality]

end AlgebraicGeometry.Scheme.Modules.Filtration.Diagram
