/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Window.Character
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.CategoryTheory.Endomorphism
public import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.Pseudofunctor
public import QPainleve.ToricQConnection.Filtration.Sheaf.Window.BaseChange

/-! # Base change of the character on a window line -/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Diagram

open Filtered
open CategoryTheory.Mod.Labelled.Restricted

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I : Type*} {D : Type*} [Fintype I]
    (E : Diagram A I D) (w : D → I → ℤ) (d : I → ℤ) (e : ℤ)
    (t : I → ℤ) (ht : e - t ⬝ᵥ d ≠ 0) {X Y : C}

-- Fix the sheaf category when elaborating scalars and characters on a diagram fibre.
local notation "Q₀" X:arg =>
  filteredAt (A := Mon.X (algebraAt A X)) (Diagram.j E X) w (Diagram.q E X)
    (Diagram.sectionMap E X) d e

local notation "F" => E.Fibre w d e
local notation "B" => E.baseChange w d e

/-- Scalar automorphisms pull back along the map on global units. -/
@[simp] theorem mapAut_labelledScalars (f : X ⟶ Y) (V : F Y)
    (u : Γ(S.obj Y, ⊤)ˣ) :
    (B f).mapAut V (labelledScalars (Q₀ Y) V u) =
      labelledScalars (Q₀ X) ((B f).obj V) (Units.map (S.map f).appTop.hom.toMonoidHom u) := by
  rw [E.baseChange_eq w d e f]
  apply Functor.mapAut_injective
    (Filtered.underlying : (Q₀ X).FullSubcategory ⥤ (S.obj X).Modules) _
  apply Aut.ext
  apply Iso.ext
  rw [Functor.mapAut_apply_asIso, Functor.mapIso_hom]
  refine (mapLabelled_scalar (S.map f) (algebraAtMap A f).hom V u).trans ?_
  let V' := (Filtered.baseChange (w := w) (d := d) (e := e) (S.map f) (algebraAtMap A f).hom
    (E.transition f) (E.transition_map f) (E.map_q f) (E.map_section f)).obj V
  exact (labelledScalars_hom _ V' (Units.map (S.map f).appTop.hom.toMonoidHom u)).symm

open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)

include ht in
/-- The nonzero-window comparison transports invertibility along the pullback. -/
theorem window_invertible_map (f : X ⟶ Y) (V : F Y)
    (hV : isInvertible (S.obj Y) (window (P := Q₀ Y) V t)) :
    isInvertible (S.obj X) (window (P := Q₀ X) ((B f).obj V) t) := by
  rw [E.baseChange_eq w d e f]
  let _ := hV
  exact (isInvertible (S.obj X)).prop_of_iso (Filtered.windowBaseChange (w := w) (d := d) (e := e)
    (S.map f) (algebraAtMap A f).hom (E.transition f) (E.transition_map f)
    (E.map_q f) (E.map_section f) t ht V).symm
    (inferInstanceAs (isInvertible (S.obj X) ((pullback (S.map f)).obj (window (P := Q₀ Y) V t))))

include ht in
/-- The window character pulls back as a global unit along any change of
scheme and any compatible change of algebra. The proof of invertibility on the target
can be inferred from the character or supplied by `window_invertible_map`. Keeping it
independent lets the formula be rewritten along `baseChange_eq`. -/
@[simp] theorem windowCharacter_map (f : X ⟶ Y) (V : F Y)
    (hV : isInvertible (S.obj Y) (window (P := Q₀ Y) V t))
    {hX : isInvertible (S.obj X) (window (P := Q₀ X) ((B f).obj V) t)} (a : Aut V) :
    windowCharacter (P := Q₀ X) ((B f).obj V) t hX
        ((B f).mapAut V a) =
      Units.map (S.map f).appTop.hom.toMonoidHom (windowCharacter (P := Q₀ Y) V t hV a) := by
  revert hX
  rw [E.baseChange_eq w d e f]
  intro hX
  let α := Filtered.windowBaseChange (w := w) (d := d) (e := e)
    (S.map f) (algebraAtMap A f).hom (E.transition f) (E.transition_map f)
    (E.map_q f) (E.map_section f) t ht V
  apply Units.ext
  apply globalSectionsSmul_injective (window
    ((Filtered.baseChange (w := w) (d := d) (e := e) (S.map f) (algebraAtMap A f).hom
      (E.transition f) (E.transition_map f) (E.map_q f) (E.map_section f)).obj V) t :
        (S.obj X).Modules)
  apply (cancel_mono α.hom).mp
  change _ ≫ _ = globalSectionsSmul _ ((S.map f).appTop ↑(windowCharacter (P := Q₀ Y) V t hV a)) ≫ _
  erw [windowCharacter_spec, Functor.mapAut_apply_asIso, Functor.mapIso_hom,
    globalSectionsSmul_naturality, ← pullback_map_globalSectionsSmul,
    windowCharacter_spec]
  exact Filtered.windowBaseChange_naturality (w := w) (d := d) (e := e)
    (S.map f) (algebraAtMap A f).hom (E.transition f) (E.transition_map f)
    (E.map_q f) (E.map_section f) t ht a.asIso.hom

include ht in
/-- Character comparison for a general arrow of the total category.
The fibre isomorphism can change both the action and all the steps. -/
theorem windowCharacter_transport (f : X ⟶ Y)
    {V : F X} {W : F Y}
    (hV : isInvertible (S.obj X) (window (P := Q₀ X) V t))
    (hW : isInvertible (S.obj Y) (window (P := Q₀ Y) W t))
    (a : V ⟶ (B f).obj W)
    (x : Aut V) (y : Aut W) (h : x.asIso.hom ≫ a = a ≫ (B f).map y.asIso.hom) :
    windowCharacter (P := Q₀ X) V t hV x =
      Units.map (S.map f).appTop.hom.toMonoidHom (windowCharacter (P := Q₀ Y) W t hW y) := by
  have hX := E.window_invertible_map w d e t ht f W hW
  rw [← E.windowCharacter_map w d e t ht f W hW (hX := hX) y]
  exact windowCharacter_eq_of_intertwines (P := Q₀ X) V t hV hX a x _ h

end AlgebraicGeometry.Scheme.Modules.Filtration.Diagram
