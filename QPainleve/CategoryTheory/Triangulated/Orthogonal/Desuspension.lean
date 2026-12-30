/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Bousfield
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal
import TauCeti.CategoryTheory.Triangulated.HomExact

/-! # Orthogonal lifting for a class closed under desuspension -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    (P : ObjectProperty C) [P.IsStableUnderShiftBy (-1 : ℤ)] {T : Triangle C}

/-- If the first term is left orthogonal to `P`, maps into objects of `P`
factor uniquely through the second arrow. -/
theorem isLocal_of_leftOrthogonal_obj₁ (hT : T ∈ distTriang C)
    (h : P.leftOrthogonal T.obj₁) : P.isLocal T.mor₂ := by
  intro Y hY
  refine ⟨T.mor₂_comp_injective hT ?_, fun f ↦ ?_⟩
  · exact (forall_shift_hom_eq_zero_iff T.obj₁ Y (add_neg_cancel (1 : ℤ))).mpr
      fun g ↦ h g (P.le_shift (-1 : ℤ) Y hY)
  · exact (Triangle.exact_leftComp hT Y f).mp (h _ hY)

/-- If the third term belongs to `P`, maps from objects left orthogonal to `P`
lift uniquely along the first arrow. -/
theorem isColocal_leftOrthogonal_of_obj₃ (hT : T ∈ distTriang C)
    (h : P T.obj₃) : P.leftOrthogonal.isColocal T.mor₁ := by
  intro X hX
  exact ⟨T.comp_mor₁_injective hT fun g ↦ hX g (P.le_shift (-1 : ℤ) _ h),
    fun f ↦ (Triangle.exact_rightComp hT X f).mp (hX _ h)⟩

end CategoryTheory.ObjectProperty
