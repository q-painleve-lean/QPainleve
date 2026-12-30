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

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasShift C ℤ]

namespace Functor

variable (F : C ⥤ C) [F.CommShift ℤ]

@[simp] theorem mapTriangle_iterate_obj₁ (T : Triangle C) (n : ℕ) :
    (F.mapTriangle.obj^[n] T).obj₁ = F.obj^[n] T.obj₁ :=
  Function.Semiconj.iterate_right
    (show Function.Semiconj Triangle.obj₁ F.mapTriangle.obj F.obj from fun _ ↦ rfl) n T

@[simp] theorem mapTriangle_iterate_obj₂ (T : Triangle C) (n : ℕ) :
    (F.mapTriangle.obj^[n] T).obj₂ = F.obj^[n] T.obj₂ :=
  Function.Semiconj.iterate_right
    (show Function.Semiconj Triangle.obj₂ F.mapTriangle.obj F.obj from fun _ ↦ rfl) n T

@[simp] theorem mapTriangle_iterate_obj₃ (T : Triangle C) (n : ℕ) :
    (F.mapTriangle.obj^[n] T).obj₃ = F.obj^[n] T.obj₃ :=
  Function.Semiconj.iterate_right
    (show Function.Semiconj Triangle.obj₃ F.mapTriangle.obj F.obj from fun _ ↦ rfl) n T

/-- Iteration of a triangulated endofunctor preserves distinguished triangles. -/
theorem mapTriangle_iterate_distinguished [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    [F.IsTriangulated] {T : Triangle C} (hT : T ∈ distTriang C) (n : ℕ) :
    F.mapTriangle.obj^[n] T ∈ distTriang C :=
  Set.MapsTo.iterate
    (show Set.MapsTo F.mapTriangle.obj (distTriang C) (distTriang C) from
      fun _ h ↦ F.map_distinguished _ h) n hT

end Functor

namespace ObjectProperty

variable [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [HasZeroObject C] [Pretriangulated C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    (F : C ⥤ C) [F.CommShift ℤ] [F.IsTriangulated]

/-- Closure at the first vertex applies after iterating a triangulated endofunctor. -/
theorem ext_iterate_of_isTriangulatedClosed₁ [P.IsTriangulatedClosed₁]
    {T : Triangle C} (hT : T ∈ distTriang C) (n : ℕ) :
    P (F.obj^[n] T.obj₂) → P (F.obj^[n] T.obj₃) → P (F.obj^[n] T.obj₁) := by
  simpa only [Functor.mapTriangle_iterate_obj₁, Functor.mapTriangle_iterate_obj₂,
    Functor.mapTriangle_iterate_obj₃] using
    P.ext_of_isTriangulatedClosed₁ _ (F.mapTriangle_iterate_distinguished hT n)

/-- Closure at the second vertex applies after iterating a triangulated endofunctor. -/
theorem ext_iterate_of_isTriangulatedClosed₂ [P.IsTriangulatedClosed₂]
    {T : Triangle C} (hT : T ∈ distTriang C) (n : ℕ) :
    P (F.obj^[n] T.obj₁) → P (F.obj^[n] T.obj₃) → P (F.obj^[n] T.obj₂) := by
  simpa only [Functor.mapTriangle_iterate_obj₁, Functor.mapTriangle_iterate_obj₂,
    Functor.mapTriangle_iterate_obj₃] using
    P.ext_of_isTriangulatedClosed₂ _ (F.mapTriangle_iterate_distinguished hT n)

/-- Closure at the third vertex applies after iterating a triangulated endofunctor. -/
theorem ext_iterate_of_isTriangulatedClosed₃ [P.IsTriangulatedClosed₃]
    {T : Triangle C} (hT : T ∈ distTriang C) (n : ℕ) :
    P (F.obj^[n] T.obj₁) → P (F.obj^[n] T.obj₂) → P (F.obj^[n] T.obj₃) := by
  simpa only [Functor.mapTriangle_iterate_obj₁, Functor.mapTriangle_iterate_obj₂,
    Functor.mapTriangle_iterate_obj₃] using
    P.ext_of_isTriangulatedClosed₃ _ (F.mapTriangle_iterate_distinguished hT n)

end ObjectProperty

end CategoryTheory
