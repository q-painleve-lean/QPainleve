/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.HomShift.Finite
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Generator
import QPainleve.CategoryTheory.Triangulated.Generators.Finite
import QPainleve.CategoryTheory.Linear.ScalarEndomorphism
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal

/-! # Finiteness of graded Hom for semiorthogonal sequences -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- Every object left orthogonal to the shifts of a generator has finite graded
maps to the generator, with empty support. -/
theorem ObjectProperty.leftOrthogonal_triangEnvelope_le_finiteHomShifts
    (R : Type*) [Semiring R] [Linear R C] (E : C) :
    (singleton E).triangEnvelope.leftOrthogonal ≤ finiteHomShifts R E := by
  intro A h
  rw [leftOrthogonal_triangEnvelope, leftOrthogonal_shiftClosure_singleton_iff] at h
  have (d : ℤ) : Subsingleton (A ⟶ E⟦d⟧) := ⟨fun f g ↦ (h d f).trans (h d g).symm⟩
  exact (finiteHomShifts_iff _ _ _).mpr ⟨Set.finite_empty.subset fun d hd ↦
    (not_nontrivial_iff_subsingleton.mpr (this d) hd).elim, fun d ↦ inferInstance⟩

variable {n : ℕ} {E : Fin n → C} {R : Type*} [CommRing R] [Linear R C]
    [∀ i : ℤ, (shiftFunctor C i).Linear R]
    (ht : ∀ i (d : ℤ), d ≠ 0 → Subsingleton (E i ⟶ (E i)⟦d⟧))
    (he : ∀ i, Function.Surjective (algebraMap R (End (E i))))
    (ho : ∀ i j, i < j → ∀ d : ℤ, Subsingleton (E i ⟶ (E j)⟦d⟧))
    (hf : ∀ i j, j < i → finiteHomShifts R (E j) (E i))

include ht he ho hf in
/-- Only the direction not controlled by semiorthogonality needs a separate
finiteness check. Finiteness then extends to the whole envelope at each index. -/
theorem ObjectProperty.triangEnvelope_le_finiteHomShifts_of_semiorthogonal
    [IsNoetherianRing R] (i j : Fin n) :
    (singleton (E i)).triangEnvelope ≤ finiteHomShifts R (E j) := by
  rw [triangEnvelope_le_iff, singleton_le_iff]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact leftOrthogonal_triangEnvelope_le_finiteHomShifts R _ _
      (leftOrthogonal_of_subsingleton (ho i j hij))
  · have hi : (singleton (E i)).triangEnvelopeIter 0 (E i) :=
      (singleton (E i)).le_triangEnvelopeIter 0 _ (by simp)
    exact (finiteHomShifts_iff _ _ _).mpr
      ⟨finite_support_hom_shift_of_triangEnvelopeIter_zero_singleton (ht i) hi,
        fun d ↦ finite_hom_of_triangEnvelopeIter_zero_singleton (ht i)
          (End.finite_of_surjective_algebraMap
            ((shiftFunctor C d).surjective_algebraMap_end (he i))) hi⟩
  · exact hf i j hij

end CategoryTheory
