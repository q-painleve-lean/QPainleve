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
  exact Filtered.mono_window (S.map f) t M h

/-- Identify a nonzero window recomputed after base change with the
pullback of the window on the original scheme. -/
def windowBaseChange (f : X ⟶ Y) (M : E.Fibre w d e Y) :
    (window ((B f).obj M) t : (S.obj X).Modules) ≅
      (pullback (S.map f)).obj (window M t) := by
  let hmon : IsMonHom (N := (pullback (S.map f)).obj (algebraAt A Y).X) (algebraAtMap A f).hom :=
    (algebraAtMap A f).isMonHom_hom
  let hepi : ∀ m, Epi (E.exists_transition f m).choose :=
    fun m ↦ (E.exists_transition f m).choose_spec.1
  exact Filtered.windowBaseChange (S.map f) (algebraAtMap A f).hom
    (fun m ↦ (E.exists_transition f m).choose)
    (fun m ↦ (E.exists_transition f m).choose_spec.2) (E.map_q f) (E.map_section f) t ht M

@[reassoc (attr := simp)]
theorem windowBaseChange_hom_arrow (f : X ⟶ Y) (M : E.Fibre w d e Y) :
    (E.windowBaseChange w d e t ht f M).hom ≫ (pullback (S.map f)).map (window M t).arrow =
      (window ((B f).obj M) t).arrow := by
  let hmon : IsMonHom (N := (pullback (S.map f)).obj (algebraAt A Y).X) (algebraAtMap A f).hom :=
    (algebraAtMap A f).isMonHom_hom
  let hepi : ∀ m, Epi (E.exists_transition f m).choose :=
    fun m ↦ (E.exists_transition f m).choose_spec.1
  exact Filtered.windowBaseChange_hom_arrow (S.map f) (algebraAtMap A f).hom
    (fun m ↦ (E.exists_transition f m).choose)
    (fun m ↦ (E.exists_transition f m).choose_spec.2) (E.map_q f) (E.map_section f) t ht M

@[reassoc] theorem windowBaseChange_naturality (f : X ⟶ Y) {M N : E.Fibre w d e Y} (a : M ⟶ N) :
    (windowIso t ((B f).map a)).hom ≫ (E.windowBaseChange w d e t ht f N).hom =
      (E.windowBaseChange w d e t ht f M).hom ≫ (pullback (S.map f)).map (windowIso t a).hom := by
  let hmon : IsMonHom (N := (pullback (S.map f)).obj (algebraAt A Y).X) (algebraAtMap A f).hom :=
    (algebraAtMap A f).isMonHom_hom
  let hepi : ∀ m, Epi (E.exists_transition f m).choose :=
    fun m ↦ (E.exists_transition f m).choose_spec.1
  exact Filtered.windowBaseChange_naturality (S.map f) (algebraAtMap A f).hom
    (fun m ↦ (E.exists_transition f m).choose)
    (fun m ↦ (E.exists_transition f m).choose_spec.2) (E.map_q f) (E.map_section f) t ht a

/-- The window comparison is natural in isomorphisms of filtered modules. -/
def windowNaturality (f : X ⟶ Y) :
    B f ⋙ windowFunctor t ≅ windowFunctor t ⋙ pullback (S.map f) :=
  NatIso.ofComponents (fun M ↦ eqToIso (windowFunctor_obj t ((B f).obj M)) ≪≫
      E.windowBaseChange w d e t ht f M ≪≫
        (pullback (S.map f)).mapIso (eqToIso (windowFunctor_obj t M).symm)) fun {M N} a ↦ by
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom,
      windowFunctor_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, windowBaseChange_naturality_assoc, ← Functor.map_comp]

@[simp] theorem windowNaturality_hom_app (f : X ⟶ Y) (M : E.Fibre w d e Y) :
    (E.windowNaturality w d e t ht f).hom.app M =
      eqToHom (windowFunctor_obj t ((B f).obj M)) ≫
        (E.windowBaseChange w d e t ht f M).hom ≫
          (pullback (S.map f)).map (eqToHom (windowFunctor_obj t M).symm) := by rfl

@[simp] theorem windowNaturality_inv_app (f : X ⟶ Y) (M : E.Fibre w d e Y) :
    (E.windowNaturality w d e t ht f).inv.app M =
      (pullback (S.map f)).map (eqToHom (windowFunctor_obj t M)) ≫
        (E.windowBaseChange w d e t ht f M).inv ≫
          eqToHom (windowFunctor_obj t ((B f).obj M)).symm := by
  simp [windowNaturality]

end AlgebraicGeometry.Scheme.Modules.Filtration.Diagram
