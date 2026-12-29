/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TStructure.Amplitude.Bounds
public import QPainleve.CategoryTheory.Triangulated.TStructure.Intermediate

/-! # Recognizing an intermediate t-structure from its heart -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (v t : TStructure C)

/-- To compare both halves of a bounded t-structure with two consecutive
translates of another one it suffices to check objects of the source heart. -/
theorem isIntermediate_iff_heart_le (hv : ∀ X, v.bounded X) (n : ℤ) :
    v.IsIntermediate t n ↔ v.heart ≤ t.ge (n - 1) ⊓ t.le n := by
  constructor
  · exact fun h X hX ↦ ⟨h.ge _ hX.2, h.le _ hX.1⟩
  · intro h
    constructor
    · intro X hX
      have := (v.le_iff_isLE X 0).mp hX
      have h' := (𝟭 C).isLE_obj_of_isLE_obj_heart v t (q := n)
        (fun Y hY ↦ ⟨(h Y hY).2⟩) (hv X).1 0
      rw [zero_add] at h'
      exact (t.le_iff_isLE _ _).mpr h'
    · intro X hX
      have := (v.ge_iff_isGE X 0).mp hX
      have h' := (𝟭 C).isGE_obj_of_isGE_obj_heart v t (p := n - 1)
        (fun Y hY ↦ ⟨(h Y hY).1⟩) (hv X).2 0
      rw [zero_add] at h'
      exact (t.ge_iff_isGE _ _).mpr h'

/-- When source heart objects are bounded for the target t-structure,
concentration of their cohomology in two adjacent degrees detects intermediacy. -/
theorem isIntermediate_iff_isZero_homologyZero_shift_obj (hv : ∀ X, v.bounded X)
    (ht : v.heart ≤ t.bounded) (n : ℤ) :
    v.IsIntermediate t n ↔ ∀ X, v.heart X → ∀ i : ℤ, i ≠ n - 1 → i ≠ n →
      IsZero ((t.homologyZero.shift i).obj X) := by
  refine ⟨fun h _ hX ↦ h.isZero_homologyZero_shift_obj hX, fun h ↦ ?_⟩
  apply (v.isIntermediate_iff_heart_le t hv n).mpr
  intro X hX
  exact ⟨(t.ge_iff_isGE _ _).mpr
    ((t.isGE_iff_isZero_homologyZero_shift_obj X (ht X hX).1 _).mpr fun i hi ↦
      h X hX i (by lia) (by lia)), (t.le_iff_isLE _ _).mpr
    ((t.isLE_iff_isZero_homologyZero_shift_obj X (ht X hX).2 _).mpr fun i hi ↦
      h X hX i (by lia) (by lia))⟩

end CategoryTheory.Triangulated.TStructure
