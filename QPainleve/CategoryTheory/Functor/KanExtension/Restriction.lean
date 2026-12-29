/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Basic

/-! # Transporting a left Kan extension across a fully faithful restriction -/

public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C D H A : Type*} [Category* C] [Category* D] [Category* H] [Category* A]

/-- Restricting along `P` preserves and reflects the Kan extension property
whenever restriction of natural transformations is bijective. This includes
passage from a quotient category back to its presentation. -/
theorem isLeftKanExtension_iff_of_fullyFaithful_whiskeringLeft
    {P : A ⥤ C} [((whiskeringLeft A C H).obj P).Full] [((whiskeringLeft A C H).obj P).Faithful]
    {L : C ⥤ D} {F : C ⥤ H} {L' : A ⥤ D} {F' : A ⥤ H} {G : D ⥤ H}
    (α : F ⟶ L ⋙ G) (β : F' ⟶ L' ⋙ G) (e : F' ≅ P ⋙ F) (i : P ⋙ L ≅ L')
    (h : β = e.hom ≫ whiskerLeft P α ≫ (associator _ _ _).inv ≫ whiskerRight i.hom G) :
    G.IsLeftKanExtension α ↔ G.IsLeftKanExtension β := by
  simp only [isLeftKanExtension_iff]
  let Φ : L.LeftExtension F ⥤ L'.LeftExtension F' :=
    StructuredArrow.map₂ (F := 𝟭 _) (G := (whiskeringLeft _ _ _).obj P) e.hom
      ((whiskeringLeft A D H).mapIso i).hom
  exact Equiv.nonempty_congr ((IsInitial.isInitialIffObj Φ _).trans
    (IsInitial.equivOfIso (StructuredArrow.isoMk (Iso.refl _) (by
      ext X
      simp [Φ, h]))))

end CategoryTheory.Functor
