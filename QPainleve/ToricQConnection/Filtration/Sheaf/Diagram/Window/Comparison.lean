/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Window.Functor
public import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.Transitions

/-! # Naturality of nonzero windows under a change of base -/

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
    (t : I → ℤ) (ht : e - t ⬝ᵥ d ≠ 0) {X Y : C}

local notation "B" => E.baseChange w d e

/-- The window inclusion of nonzero Euler characteristic remains injective
after any transition in the diagram. -/
theorem mono_window (M : E.Fibre w d e Y) (f : X ⟶ Y) (h : e - t ⬝ᵥ d ≠ 0) :
    Mono ((pullback (S.map f)).map (window M t).arrow) := by
  rw [window_eq_iInf]
  exact (allWindows_iff.mp (filteredAt_iff.mp M.property).2 t).injective_of_ne_zero h _

/-- Identify a nonzero window recomputed after base change with the
pullback of the window on the original scheme. -/
def windowBaseChange (f : X ⟶ Y) (M : E.Fibre w d e Y) :
    (window ((B f).obj M) t : (S.obj X).Modules) ≅
      (pullback (S.map f)).obj (window M t) := by
  let h := allWindows_iff.mp (filteredAt_iff.mp M.property).2 t
  exact Subobject.isoOfEq _ _ (by
      rw [window_eq_iInf]
      exact iInf_congr fun i ↦ (pulled_eq_imageSubobject (S.map f) _).symm) ≪≫
    (h.comparisonIso ht (S.map f)).symm ≪≫
    (pullback (S.map f)).mapIso (Subobject.isoOfEq _ _ (window_eq_iInf M t).symm)

@[reassoc (attr := simp)]
theorem windowBaseChange_hom_arrow (f : X ⟶ Y) (M : E.Fibre w d e Y) :
    (E.windowBaseChange w d e t ht f M).hom ≫ (pullback (S.map f)).map (window M t).arrow =
      (window ((B f).obj M) t).arrow := by
  erw [windowBaseChange, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
    Functor.mapIso_hom (pullback (S.map f)), ← Functor.map_comp, Subobject.isoOfEq,
    Subobject.ofLE_arrow]
  rw [Iso.symm_hom, ← Window.comparisonIso_hom_arrow
    (allWindows_iff.mp (filteredAt_iff.mp M.property).2 t) ht (S.map f)]
  erw [Iso.inv_hom_id_assoc, Subobject.ofLE_arrow]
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
