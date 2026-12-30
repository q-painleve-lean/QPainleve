/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Compact.Localization

/-! # Detecting thick generation of compact objects in an ambient category -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

universe v

variable {C : Type*} [Category.{v} C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {D : Type*} [Category* D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [HasZeroObject D] [Pretriangulated D]

/-- A full zero-preserving functor commuting with shifts preserves right orthogonality
to the thick envelope of a family. -/
theorem rightOrthogonal_triangEnvelope_obj_of_full
    (F : C ⥤ D) [F.Full] [F.CommShift ℤ] [F.PreservesZeroMorphisms]
    {ι : Type*} (B : ι → C) {Z : C} (h : (ofObj B).triangEnvelope.rightOrthogonal Z) :
    (ofObj (F.obj ∘ B)).triangEnvelope.rightOrthogonal (F.obj Z) := by
  rw [rightOrthogonal_triangEnvelope, rightOrthogonal_shiftClosure_iff] at h ⊢
  rintro _ ⟨i⟩ n f
  rw [← cancel_mono ((F.commShiftIso n).inv.app Z), zero_comp]
  obtain ⟨g, hg⟩ := F.map_surjective (f ≫ (F.commShiftIso n).inv.app Z)
  rw [← hg, h _ (ofObj_apply B i) n g, F.map_zero]

open TauCeti

/-- For compact objects, the double orthogonal of a small family of compact
objects recovers its thick envelope. -/
theorem triangEnvelope_iff_leftOrthogonal_rightOrthogonal_of_compact
    [IsTriangulated C] [HasCoproducts.{v} C] {P : ObjectProperty C}
    [P.Nonempty] [ObjectProperty.EssentiallySmall.{v} P]
    (hP : P ≤ IsCompactForCoproducts) {X : C} (hX : IsCompactForCoproducts X) :
    P.triangEnvelope X ↔ P.triangEnvelope.rightOrthogonal.leftOrthogonal X := by
  have := hasCoproductsOfShape_of_small.{v} C ℕ
  rw [rightOrthogonal_triangEnvelope, ← rightOrthogonal_localizingClosure,
    leftOrthogonal_rightOrthogonal_localizingClosure hP,
    localizingClosure_iff_triangEnvelope hP hX]

/-- Double orthogonality in a larger category suffices to prove thick generation
in a full subcategory. Compactness is needed only in the smaller category. -/
theorem triangEnvelope_of_leftOrthogonal_rightOrthogonal_obj
    [IsTriangulated C] [HasCoproducts.{v} C]
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.CommShift ℤ] [F.PreservesZeroMorphisms]
    {ι : Type*} [Nonempty ι] [_root_.Small.{v} ι] (B : ι → C)
    (hB : ∀ i, IsCompactForCoproducts (B i)) {X : C} (hX : IsCompactForCoproducts X)
    (h : (ofObj (F.obj ∘ B)).triangEnvelope.rightOrthogonal.leftOrthogonal (F.obj X)) :
    (ofObj B).triangEnvelope X := by
  rw [triangEnvelope_iff_leftOrthogonal_rightOrthogonal_of_compact
    ((ofObj_le_iff B _).mpr hB) hX]
  intro Z g hZ
  apply F.map_injective
  rw [F.map_zero]
  exact h (F.map g) (rightOrthogonal_triangEnvelope_obj_of_full F B hZ)

end CategoryTheory.ObjectProperty
