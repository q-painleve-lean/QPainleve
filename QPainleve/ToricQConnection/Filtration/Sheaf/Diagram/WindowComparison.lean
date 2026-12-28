/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Window.Functor
public import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.Transitions

/-! # Naturality of positive windows under a change of base -/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Diagram

open Filtered

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I : Type*} {D : Type*} [Fintype I]
    (E : Diagram A I D) (w : D → I → ℤ) (d : I → ℤ) (e : ℤ)
    (t : I → ℤ) (ht : 0 < e - t ⬝ᵥ d) {X Y : C}

local notation "B" => E.baseChange w d e

/-- The window inclusion of positive Euler characteristic remains injective
after any transition in the diagram. -/
theorem mono_window (M : E.Fibre w d e Y) (f : X ⟶ Y) (h : 0 < e - t ⬝ᵥ d) :
    Mono ((pullback (S.map f)).map (window M t).arrow) := by
  rw [window_eq_iInf]
  exact (allWindows_iff.mp (filteredAt_iff.mp M.property).2 t).injective h _

/-- Identify a positive window recomputed after base change with the
pullback of the window on the original scheme. -/
def windowBaseChange (f : X ⟶ Y) (M : E.Fibre w d e Y) :
    (window ((B f).obj M) t : (S.obj X).Modules) ≅
      (pullback (S.map f)).obj (window M t) := by
  refine Subobject.isoOfEq (window ((B f).obj M) t) (pulled (S.map f) (window M t)) ?_ ≪≫
    (pulledIso (S.map f) (window M t) (E.mono_window w d e t M f ht)).symm
  let _ : IsMonHom (N := (pullback (S.map f)).obj (algebraAt A Y).X) (algebraAtMap A f).hom :=
    (algebraAtMap A f).isMonHom_hom
  let _ : ∀ m, Epi (E.exists_transition f m).choose :=
    fun m ↦ (E.exists_transition f m).choose_spec.1
  exact Filtered.baseChange_window_of_ne_zero (S.map f) (algebraAtMap A f).hom
    (fun m ↦ (E.exists_transition f m).choose)
    (fun m ↦ (E.exists_transition f m).choose_spec.2) (E.map_q f) (E.map_section f) M t ht.ne'

@[reassoc (attr := simp)]
theorem windowBaseChange_hom_arrow (f : X ⟶ Y) (M : E.Fibre w d e Y) :
    (E.windowBaseChange w d e t ht f M).hom ≫ (pullback (S.map f)).map (window M t).arrow =
      (window ((B f).obj M) t).arrow := by
  erw [windowBaseChange, Iso.trans_hom, Category.assoc, Iso.symm_hom,
    ← pulledIso_hom_arrow (S.map f) (window M t) (E.mono_window w d e t M f ht),
    Iso.inv_hom_id_assoc, Subobject.isoOfEq, Subobject.ofLE_arrow]
  rfl

/-- The window comparison is natural in isomorphisms of filtered modules. -/
def windowNaturality (f : X ⟶ Y) :
    B f ⋙ windowFunctor t ≅ windowFunctor t ⋙ pullback (S.map f) :=
  NatIso.ofComponents (fun M ↦ E.windowBaseChange w d e t ht f M) fun {M N} a ↦ by
    let _ := E.mono_window w d e t N f ht
    apply (cancel_mono ((pullback (S.map f)).map (window N t).arrow)).mp
    dsimp only [Functor.comp_map, windowFunctor]
    erw [Category.assoc, windowBaseChange_hom_arrow, windowIso_hom_arrow,
      Category.assoc, ← Functor.map_comp, windowIso_hom_arrow, Functor.map_comp,
      windowBaseChange_hom_arrow_assoc]
    rfl

@[simp] theorem windowNaturality_hom_app (f : X ⟶ Y) (M : E.Fibre w d e Y) :
    (E.windowNaturality w d e t ht f).hom.app M = (E.windowBaseChange w d e t ht f M).hom := by
  rfl

@[simp] theorem windowNaturality_inv_app (f : X ⟶ Y) (M : E.Fibre w d e Y) :
    (E.windowNaturality w d e t ht f).inv.app M = (E.windowBaseChange w d e t ht f M).inv := by
  rfl

end AlgebraicGeometry.Scheme.Modules.Filtration.Diagram
