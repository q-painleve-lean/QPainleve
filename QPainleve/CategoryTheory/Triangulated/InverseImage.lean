/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-! # Inverse images of extension-closed classes -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Pulling an extension-closed class back along a triangulated functor does
not require the class to be closed under shifts. -/
instance (P : ObjectProperty D) [P.IsTriangulatedClosed₂] [P.IsClosedUnderIsomorphisms]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] :
    (P.inverseImage F).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ ↦ P.ext_of_isTriangulatedClosed₂ _ (F.map_distinguished T hT) h₁ h₃

end CategoryTheory.ObjectProperty
