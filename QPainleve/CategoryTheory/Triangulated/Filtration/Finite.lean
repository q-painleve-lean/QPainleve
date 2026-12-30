/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.Factors
public import QPainleve.CategoryTheory.Triangulated.HomShift.Finite
public import Mathlib.CategoryTheory.Triangulated.Generators

/-! # Finite graded Hom along a filtration -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory.ComposableArrows

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {n : ℕ}

/-- Finite graded Hom into an arbitrary test object propagates from the
initial term and the generators for the factors up to the selected stage.
Neither the generators nor the factors need to be semiorthogonal. -/
theorem DistinguishedFactors.finiteHomShifts_obj {R : Type*} [Ring R]
    [IsNoetherianRing R] [Linear R C] [∀ i : ℤ, (shiftFunctor C i).Linear R]
    {M : ComposableArrows C n} (T : M.DistinguishedFactors)
    {F : C} (h₀ : finiteHomShifts R F M.left) (k : Fin (n + 1)) {E : Fin n → C}
    (hE : ∀ i : Fin n, i.succ ≤ k → finiteHomShifts R F (E i))
    (h : ∀ i : Fin n, i.succ ≤ k → (singleton (E i)).triangEnvelope (T.obj i)) :
    finiteHomShifts R F (M.obj k) := by
  refine T.prop_obj h₀ k fun i hi ↦ ?_
  have hle : (singleton (E i)).triangEnvelope ≤ finiteHomShifts R F :=
    (triangEnvelope_le_iff _).mpr (singleton_le_iff.mpr (hE i hi))
  exact hle _ (h i hi)

end CategoryTheory.ComposableArrows
