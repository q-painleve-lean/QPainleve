/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions.OfAdjunction
import QPainleve.CategoryTheory.Triangulated.Orthogonal.Adjunction

/-! # Verdier localization for a right adjoint -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)
    [L.essImage.IsStableUnderShift ℤ]

include a in
/-- A right adjoint with shift-stable left adjoint image inverts exactly the
morphisms whose cones belong to its kernel. -/
theorem trW_kernel_eq_inverseImage_isomorphisms :
    R.kernel.trW = (MorphismProperty.isomorphisms C).inverseImage R := by
  ext X Y f
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
  have : R.kernel.IsClosedUnderIsomorphisms :=
    ⟨fun e hz ↦ IsZero.of_iso hz (R.mapIso e.symm)⟩
  exact (R.kernel.trW_iff_of_distinguished _ hT).trans (a.isZero_obj_obj₃_iff_isIso_map hT)

include a in
/-- A right adjoint with fully faithful left adjoint of shift-stable image is a
Verdier localization at the morphisms with cone in its kernel. -/
theorem isLocalization_rightAdjoint_trW_kernel [L.Full] [L.Faithful] :
    R.IsLocalization R.kernel.trW := by
  rw [a.trW_kernel_eq_inverseImage_isomorphisms]
  exact a.isLocalization_rightAdjoint'

end CategoryTheory.Adjunction
