/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TStructure.Amplitude.Adjacent
public import QPainleve.CategoryTheory.Triangulated.Conservative

/-! # Conservativity for functors with two adjacent degrees on the heart -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated

namespace CategoryTheory

variable {C I : Type*} {D : I → Type*} [Category* C] [∀ i, Category* (D i)]
  [Preadditive C] [∀ i, Preadditive (D i)] [HasZeroObject C] [∀ i, HasZeroObject (D i)]
  [HasShift C ℤ] [∀ i, HasShift (D i) ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ i, ∀ n : ℤ, (shiftFunctor (D i) n).Additive]
  [Pretriangulated C] [∀ i, Pretriangulated (D i)]
  (F : ∀ i, C ⥤ D i) [∀ i, (F i).CommShift ℤ] [∀ i, (F i).IsTriangulated]

variable [IsTriangulated C] [∀ i, IsTriangulated (D i)]
  (v : TStructure C) (t : ∀ i, TStructure (D i)) {p : I → ℤ}
  (hl : ∀ i Y, v.heart Y → (t i).IsGE ((F i).obj Y) (p i))
  (hu : ∀ i Y, v.heart Y → (t i).IsLE ((F i).obj Y) (p i + 1))

include hl hu

/-- If the image of the heart under each functor occupies two consecutive
degrees, then joint detection of zero objects in the heart suffices for all
bounded objects. The degrees can vary with the functor. -/
theorem Triangulated.TStructure.isZero_of_forall_isZero_obj_of_adjacent
    (h : ∀ Y, v.heart Y → (∀ i, IsZero ((F i).obj Y)) → IsZero Y)
    {X : C} (hX : v.bounded X) (hz : ∀ i, IsZero ((F i).obj X)) : IsZero X := by
  apply (v.isZero_iff_isZero_homologyZero_shift_obj X hX).mpr
  intro n
  let Y := (v.homologyZero.shift n).obj X
  have hY : IsZero Y.obj := h Y.obj Y.property fun i ↦
    ((F i).isZero_obj_iff_forall_isZero_obj_homologyZero_shift_of_adjacent
      v (t i) (hl i) (hu i) hX).mp (hz i) n
  exact IsZero.of_full_of_faithful_of_isZero v.heart.ι Y hY

/-- For a bounded source, functors with adjacent image degrees jointly reflect
isomorphisms exactly when they jointly detect zero objects of the heart. -/
theorem jointlyReflectIsomorphisms_iff_forall_isZero_obj_heart_of_adjacent
    (hv : ∀ X, v.bounded X) :
    JointlyReflectIsomorphisms F ↔
      ∀ Y, v.heart Y → (∀ i, IsZero ((F i).obj Y)) → IsZero Y := by
  rw [jointlyReflectIsomorphisms_iff_forall_isZero_obj]
  exact ⟨fun h Y _ ↦ h Y, fun h X ↦
    Triangulated.TStructure.isZero_of_forall_isZero_obj_of_adjacent F v t hl hu h (hv X)⟩

end CategoryTheory
