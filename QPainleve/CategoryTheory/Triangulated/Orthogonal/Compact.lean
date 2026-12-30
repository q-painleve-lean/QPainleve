/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Functor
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

open TauCeti

/-- For compact objects, the double orthogonal of a small family of compact
objects recovers its thick envelope. -/
theorem triangEnvelope_iff_leftOrthogonal_rightOrthogonal_of_isCompactForCoproducts
    [IsTriangulated C] [HasCoproducts.{v} C] {P : ObjectProperty C}
    [P.Nonempty] [ObjectProperty.EssentiallySmall.{v} P]
    (hP : P ≤ IsCompactForCoproducts) {X : C} (hX : IsCompactForCoproducts X) :
    P.triangEnvelope X ↔ P.triangEnvelope.rightOrthogonal.leftOrthogonal X := by
  have := hasCoproductsOfShape_of_small.{v} C ℕ
  rw [rightOrthogonal_triangEnvelope, ← rightOrthogonal_localizingClosure,
    leftOrthogonal_rightOrthogonal_localizingClosure hP,
    localizingClosure_iff_triangEnvelope hP hX]

/-- To recover compact objects in a full subcategory, one can test the
double orthogonal using only targets from that subcategory. -/
theorem triangEnvelope_of_hom_eq_zero_of_rightOrthogonal_obj
    [IsTriangulated C] [HasCoproducts.{v} C]
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.CommShift ℤ]
    {ι : Type*} [Nonempty ι] [_root_.Small.{v} ι] (B : ι → C)
    (hB : ∀ i, IsCompactForCoproducts (B i)) {X : C} (hX : IsCompactForCoproducts X)
    (h : ∀ ⦃Z : C⦄ (g : F.obj X ⟶ F.obj Z),
      (ofObj (F.obj ∘ B)).triangEnvelope.rightOrthogonal (F.obj Z) → g = 0) :
    (ofObj B).triangEnvelope X := by
  rw [triangEnvelope_iff_leftOrthogonal_rightOrthogonal_of_isCompactForCoproducts
    ((ofObj_le_iff B _).mpr hB) hX]
  intro Z g hZ
  apply F.map_injective
  rw [F.map_zero]
  exact h (F.map g) (rightOrthogonal_triangEnvelope_obj_of_full F B hZ)

/-- Double orthogonality in a larger category suffices to prove thick generation
in a full subcategory. Compactness is needed only in the smaller category. -/
theorem triangEnvelope_of_leftOrthogonal_rightOrthogonal_obj
    [IsTriangulated C] [HasCoproducts.{v} C]
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.CommShift ℤ]
    {ι : Type*} [Nonempty ι] [_root_.Small.{v} ι] (B : ι → C)
    (hB : ∀ i, IsCompactForCoproducts (B i)) {X : C} (hX : IsCompactForCoproducts X)
    (h : (ofObj (F.obj ∘ B)).triangEnvelope.rightOrthogonal.leftOrthogonal (F.obj X)) :
    (ofObj B).triangEnvelope X :=
  triangEnvelope_of_hom_eq_zero_of_rightOrthogonal_obj F B hB hX (fun _ g ↦ h g)

end CategoryTheory.ObjectProperty
