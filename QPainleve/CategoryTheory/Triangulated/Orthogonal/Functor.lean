/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Orthogonal.Generators

/-! # Orthogonality to thick envelopes under full functors -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {D : Type*} [Category* D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [HasZeroObject D] [Pretriangulated D]

/-- A full functor commuting with shifts preserves right orthogonality
to the thick envelope of a family. -/
theorem rightOrthogonal_triangEnvelope_obj_of_full
    (F : C ⥤ D) [F.Full] [F.CommShift ℤ]
    {ι : Type*} (B : ι → C) {Z : C} (h : (ofObj B).triangEnvelope.rightOrthogonal Z) :
    (ofObj (F.obj ∘ B)).triangEnvelope.rightOrthogonal (F.obj Z) := by
  rw [rightOrthogonal_triangEnvelope, rightOrthogonal_shiftClosure_iff] at h ⊢
  rintro _ ⟨i⟩ n f
  rw [← cancel_mono ((F.commShiftIso n).inv.app Z), zero_comp]
  obtain ⟨g, hg⟩ := F.map_surjective (f ≫ (F.commShiftIso n).inv.app Z)
  rw [← hg, h _ (ofObj_apply B i) n g, F.map_zero]

end CategoryTheory.ObjectProperty
