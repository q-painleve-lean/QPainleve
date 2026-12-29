/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TStructure.Amplitude.Bounds
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact

/-! # Testing t-exactness on the heart -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (v : TStructure C) (t : TStructure D)

variable [CategoryTheory.IsTriangulated C]

/-- If every source object is bounded below, the image of the heart detects
right t-exactness. -/
theorem rightTExact_iff_isLE_obj_heart (hv : ∀ X, v.plus X) :
    F.RightTExact v t ↔ ∀ Y, v.heart Y → t.IsLE (F.obj Y) 0 := by
  constructor
  · intro h Y hY
    have := ((v.mem_heart_iff Y).mp hY).1
    exact F.isLE_obj v t Y 0
  · intro h
    apply RightTExact.mk
    intro X _
    exact F.isLE_obj_of_isLE_obj_heart v t h (hv X) 0

/-- If every source object is bounded above, the image of the heart detects
left t-exactness. -/
theorem leftTExact_iff_isGE_obj_heart (hv : ∀ X, v.minus X) :
    F.LeftTExact v t ↔ ∀ Y, v.heart Y → t.IsGE (F.obj Y) 0 := by
  constructor
  · intro h Y hY
    have := ((v.mem_heart_iff Y).mp hY).2
    exact F.isGE_obj v t Y 0
  · intro h
    apply LeftTExact.mk
    intro X _
    exact F.isGE_obj_of_isGE_obj_heart v t h (hv X) 0

/-- A triangulated functor out of a bounded t-structure is t-exact if and
only if it sends the heart into the heart. -/
theorem tExact_iff_heart_le_inverseImage (hv : ∀ X, v.bounded X) :
    F.TExact v t ↔ v.heart ≤ t.heart.inverseImage F := by
  have hr := F.rightTExact_iff_isLE_obj_heart v t fun X ↦ (hv X).1
  have hl := F.leftTExact_iff_isGE_obj_heart v t fun X ↦ (hv X).2
  constructor
  · intro h X hX
    exact (t.mem_heart_iff _).mpr ⟨hr.mp h.rightTExact X hX, hl.mp h.leftTExact X hX⟩
  · intro h
    exact ⟨hr.mpr fun X hX ↦ ((t.mem_heart_iff _).mp (h X hX)).1,
      hl.mpr fun X hX ↦ ((t.mem_heart_iff _).mp (h X hX)).2⟩

end CategoryTheory.Functor
