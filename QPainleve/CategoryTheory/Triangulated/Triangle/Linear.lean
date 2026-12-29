/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor

/-! # Additivity and linearity of the induced functor on triangles -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Pretriangulated.Triangle

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [HasShift C ℤ] [HasShift D ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] (F : C ⥤ D) [F.CommShift ℤ]

instance [F.Additive] : F.mapTriangle.Additive where
  map_add := by intros; ext <;> simp

instance {R : Type*} [Semiring R] [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Linear R]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Linear R] [F.Linear R] :
    F.mapTriangle.Linear R where
  map_smul := by intros; ext <;> simp

end CategoryTheory.Functor
