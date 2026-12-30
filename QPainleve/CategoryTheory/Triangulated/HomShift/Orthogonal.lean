/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.HomShift.Finite
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Generator
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal

/-! # Finiteness of graded Hom for semiorthogonal sequences -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    {R : Type*} [Semiring R] [Linear R C]

/-- When all nonzero degrees vanish, finite generation in degree zero
suffices. In particular one may take `X = Y` with finite endomorphism module. -/
theorem finiteHomShifts_of_subsingleton_of_ne_zero {X Y : C}
    (ht : ∀ d : ℤ, d ≠ 0 → Subsingleton (X ⟶ Y⟦d⟧))
    (hf : Module.Finite R (X ⟶ Y)) : finiteHomShifts R Y X := by
  rw [finiteHomShifts_iff]
  refine ⟨(Set.finite_singleton 0).subset fun d hd ↦ ?_, fun d ↦ ?_⟩
  · by_contra h
    exact not_nontrivial_iff_subsingleton.mpr (ht d h) hd
  · by_cases h : d = 0
    · subst d
      exact (Module.Finite.equiv_iff
        (Linear.homCongr R (Iso.refl X) ((shiftFunctorZero C ℤ).app Y))).mpr hf
    · have := ht d h
      infer_instance

/-- Graded orthogonality implies finiteness with empty support. -/
theorem finiteHomShifts_of_subsingleton (R : Type*) [Semiring R] [Linear R C] {X Y : C}
    (h : ∀ d : ℤ, Subsingleton (X ⟶ Y⟦d⟧)) : finiteHomShifts R Y X := by
  exact (finiteHomShifts_iff _ _ _).mpr ⟨Set.finite_empty.subset fun d hd ↦
    (not_nontrivial_iff_subsingleton.mpr (h d) hd).elim, fun d ↦ by have := h d; infer_instance⟩

/-- To test one pair, only the endomorphisms of the target and the
corresponding directed vanishing or finiteness condition are needed. -/
theorem finiteHomShifts_of_semiorthogonal {ι : Type*} [LinearOrder ι]
    {E : ι → C} (i j : ι)
    (ht : ∀ d : ℤ, d ≠ 0 → Subsingleton (E j ⟶ (E j)⟦d⟧))
    (he : Module.Finite R (E j ⟶ E j))
    (ho : i < j → ∀ d : ℤ, Subsingleton (E i ⟶ (E j)⟦d⟧))
    (hf : j < i → finiteHomShifts R (E j) (E i)) : finiteHomShifts R (E j) (E i) := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact finiteHomShifts_of_subsingleton R (ho hij)
  · exact finiteHomShifts_of_subsingleton_of_ne_zero ht he
  · exact hf hij

variable [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- Every object left orthogonal to the thick envelope has finite graded
maps to the generator. -/
theorem leftOrthogonal_triangEnvelope_le_finiteHomShifts
    (R : Type*) [Semiring R] [Linear R C] (E : C) :
    (singleton E).triangEnvelope.leftOrthogonal ≤ finiteHomShifts R E := by
  intro A h
  rw [leftOrthogonal_triangEnvelope, leftOrthogonal_shiftClosure_singleton_iff] at h
  exact finiteHomShifts_of_subsingleton R fun d ↦ ⟨fun f g ↦ (h d f).trans (h d g).symm⟩

end CategoryTheory.ObjectProperty
