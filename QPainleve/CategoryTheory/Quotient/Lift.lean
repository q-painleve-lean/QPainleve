/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Quotient

/-! # Strict factorization and essential image of a quotient functor -/

public section

namespace CategoryTheory.Quotient

variable {C D : Type*} [Category* C] [Category* D] (r : HomRel C) (F : C ⥤ D)

/-- Strict descent is unique and amounts to identifying related morphisms. -/
theorem existsUnique_lift_iff :
    (∃! H : Quotient r ⥤ D, functor r ⋙ H = F) ↔
      ∀ X Y (f g : X ⟶ Y), r f g → F.map f = F.map g := by
  constructor
  · rintro ⟨H, rfl, _⟩ X Y f g h
    exact congrArg H.map (Quotient.sound r h)
  · intro h
    exact ⟨lift r F h, lift_spec r F h, fun K ↦ lift_unique r F h K⟩

/-- Descent up to natural isomorphism has the same criterion as strict descent. -/
theorem mem_essImage_whiskeringLeft_iff :
    ((Functor.whiskeringLeft _ _ D).obj (functor r)).essImage F ↔
      ∀ X Y (f g : X ⟶ Y), r f g → F.map f = F.map g := by
  constructor
  · rintro ⟨H, ⟨e⟩⟩ X Y f g h
    apply (cancel_epi (e.hom.app X)).mp
    rw [← e.hom.naturality, ← e.hom.naturality]
    exact congrArg (· ≫ e.hom.app Y) (congrArg H.map (Quotient.sound r h))
  · intro h
    obtain ⟨H, e, _⟩ := (existsUnique_lift_iff r F).mpr h
    exact ⟨H, ⟨eqToIso e⟩⟩

end CategoryTheory.Quotient
