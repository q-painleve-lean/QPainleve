/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions.OfAdjunction

/-! # Verdier localization for a right adjoint -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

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

namespace Adjunction

variable {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)
    [R.CommShift ℤ] [R.IsTriangulated] [L.Full] [L.Faithful]

include a in
/-- An exact right adjoint with fully faithful left adjoint is a Verdier localization
at the morphisms with cone in its kernel. -/
theorem isLocalization_rightAdjoint_trW_kernel : R.IsLocalization R.kernel.trW := by
  rw [R.trW_kernel_eq_inverseImage_isomorphisms]
  exact a.isLocalization_rightAdjoint'

end Adjunction
end CategoryTheory
