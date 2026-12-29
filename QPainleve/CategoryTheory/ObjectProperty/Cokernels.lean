/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits

/-! # Closure under cokernels from closure under coequalizers -/

public section

open CategoryTheory.Limits

namespace CategoryTheory.ObjectProperty

/-- A cokernel is a coequalizer of the given morphism and zero. -/
theorem isClosedUnderCokernels_of_isClosedUnderColimitsOfShape
    {C : Type*} [Category* C] [HasZeroMorphisms C] (P : ObjectProperty C)
    [P.IsClosedUnderColimitsOfShape WalkingParallelPair] : P.IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hX, hY⟩
    exact P.prop_of_isColimit hk (by rintro (_ | _) <;> assumption)

end CategoryTheory.ObjectProperty
