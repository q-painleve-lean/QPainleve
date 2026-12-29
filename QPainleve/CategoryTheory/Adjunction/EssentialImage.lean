/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! # Essential image of a restricted fully faithful right adjoint -/

public section

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}

/-- An object comes from the chosen subcategory under a fully faithful
right adjoint exactly when the unit is invertible and the left adjoint
takes the object into that subcategory. -/
theorem mem_essImage_ι_comp_iff (adj : L ⊣ R) [R.Full] [R.Faithful]
    (P : ObjectProperty D) [P.IsClosedUnderIsomorphisms] (Y : C) :
    (P.ι ⋙ R).essImage Y ↔ IsIso (adj.unit.app Y) ∧ P (L.obj Y) := by
  rw [Functor.essImage_ι_comp, ObjectProperty.prop_map_iff]
  constructor
  · rintro ⟨X, hX, ⟨e⟩⟩
    exact ⟨adj.isIso_unit_app_of_iso e.symm,
      P.prop_of_iso ((asIso (adj.counit.app X)).symm ≪≫ L.mapIso e) hX⟩
  · rintro ⟨hu, hY⟩
    exact ⟨_, hY, ⟨(asIso (adj.unit.app Y)).symm⟩⟩

end CategoryTheory.Adjunction
