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
open CategoryTheory.ObjectProperty

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace ObjectProperty

/-- Pulling an extension-closed class back along a triangulated functor does
not require the class to be closed under shifts. -/
instance (P : ObjectProperty D) [P.IsTriangulatedClosed₂] [P.IsClosedUnderIsomorphisms]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] :
    (P.inverseImage F).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ ↦ P.ext_of_isTriangulatedClosed₂ _ (F.map_distinguished T hT) h₁ h₃

end ObjectProperty

/-- An exact functor inverts precisely the morphisms with cone in its kernel. -/
theorem Functor.trW_kernel_eq_inverseImage_isomorphisms (R : D ⥤ C)
    [R.CommShift ℤ] [R.IsTriangulated] :
    R.kernel.trW = (MorphismProperty.isomorphisms C).inverseImage R := by
  ext X Y f
  let P : ObjectProperty C := IsZero
  have : P.IsClosedUnderIsomorphisms := ⟨fun e hz ↦ IsZero.of_iso hz e.symm⟩
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle (R.map f)
  exact (P.inverseImage_trW_iff R f).trans
    ((P.trW_iff_of_distinguished _ hT).trans (Triangle.isZero₃_iff_isIso₁ _ hT))

end CategoryTheory
