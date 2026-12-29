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

local notation "H" => overDiagram S
local notation "O" X:arg => LocallyDiscrete.mk (op X)
local notation "B" => E.baseChange w d e

/-- The window inclusion of nonzero Euler characteristic remains injective
after any transition in the diagram. -/
theorem mono_window (M : E.Fibre w d e Y) (f : X ⟶ Y) (h : e - t ⬝ᵥ d ≠ 0) :
    Mono (((H).map f.op.toLoc).toFunctor.map (window M t).arrow) := by
  exact Filtered.mono_window (w := w) (d := d) (e := e) (j := E.j Y)
    (q := E.q Y) (c := E.sectionMap Y) (S.map f) t M h

/-- Identify a nonzero window recomputed after base change with the
pullback of the window on the original scheme. -/
def windowBaseChange (f : X ⟶ Y) (M : E.Fibre w d e Y) :
    (window ((B f).obj M) t : (H).obj (O X)) ≅
      ((H).map f.op.toLoc).toFunctor.obj (window M t) := by
  exact Filtered.windowBaseChange (w := w) (d := d) (e := e)
    (S.map f) (algebraAtMap A f).hom (E.transition f) (E.transition_map f)
    (E.map_q f) (E.map_section f) t ht M

local notation "T₀" => E.windowBaseChange w d e t ht

@[reassoc (attr := simp)]
theorem windowBaseChange_inv_arrow (f : X ⟶ Y) (M : E.Fibre w d e Y) :
    (T₀ f M).inv ≫ (window ((B f).obj M) t).arrow =
      ((H).map f.op.toLoc).toFunctor.map (window M t).arrow := by
  exact Filtered.windowBaseChange_inv_arrow (w := w) (d := d) (e := e)
    (S.map f) (algebraAtMap A f).hom (E.transition f) (E.transition_map f)
    (E.map_q f) (E.map_section f) t ht M

@[reassoc (attr := simp)]
theorem windowBaseChange_hom_arrow (f : X ⟶ Y) (M : E.Fibre w d e Y) :
    (T₀ f M).hom ≫ ((H).map f.op.toLoc).toFunctor.map (window M t).arrow =
      (window ((B f).obj M) t).arrow := by
  exact Filtered.windowBaseChange_hom_arrow (w := w) (d := d) (e := e)
    (S.map f) (algebraAtMap A f).hom (E.transition f) (E.transition_map f)
    (E.map_q f) (E.map_section f) t ht M

@[reassoc] theorem windowBaseChange_naturality (f : X ⟶ Y) {M N : E.Fibre w d e Y} (g : M ⟶ N) :
    (Mod.Labelled.windowIso t ((B f).map g).hom).hom ≫ (T₀ f N).hom =
      (T₀ f M).hom ≫ ((H).map f.op.toLoc).toFunctor.map (Mod.Labelled.windowIso t g.hom).hom := by
  exact Filtered.windowBaseChange_naturality (w := w) (d := d) (e := e)
    (S.map f) (algebraAtMap A f).hom (E.transition f) (E.transition_map f)
    (E.map_q f) (E.map_section f) t ht g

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
