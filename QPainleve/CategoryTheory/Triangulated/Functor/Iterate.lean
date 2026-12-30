/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-! # Closure under iterated images of distinguished triangles -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    (F : C ⥤ C) [F.CommShift ℤ] [F.IsTriangulated]

/-- Closure at the second vertex applies after iterating a triangulated endofunctor. -/
theorem ext_iterate_of_isTriangulatedClosed₂ [P.IsTriangulatedClosed₂]
    {T : Triangle C} (hT : T ∈ distTriang C) (n : ℕ) :
    P (F.obj^[n] T.obj₁) → P (F.obj^[n] T.obj₃) → P (F.obj^[n] T.obj₂) := by
  induction n generalizing T with
  | zero => exact P.ext_of_isTriangulatedClosed₂ T hT
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    exact ih (F.map_distinguished T hT)

/-- Closure at the third vertex applies after iterating a triangulated endofunctor. -/
theorem ext_iterate_of_isTriangulatedClosed₃ [P.IsTriangulatedClosed₃]
    {T : Triangle C} (hT : T ∈ distTriang C) (n : ℕ) :
    P (F.obj^[n] T.obj₁) → P (F.obj^[n] T.obj₂) → P (F.obj^[n] T.obj₃) := by
  induction n generalizing T with
  | zero => exact P.ext_of_isTriangulatedClosed₃ T hT
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    exact ih (F.map_distinguished T hT)

end CategoryTheory.ObjectProperty
