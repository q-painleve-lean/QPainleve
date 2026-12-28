/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.Span

/-!
# Image ideal of a projected matrix row
-/

public section

namespace Matrix

/-- Keeping a single row in a presentation gives the ideal of its entries. -/
theorem range_proj_mulVecLin {R m n : Type*} [CommSemiring R] [Fintype n]
    (M : Matrix m n R) (i : m) :
    LinearMap.range (LinearMap.proj i ∘ₗ M.mulVecLin) = Ideal.span (Set.range (M i)) := by
  have he : LinearMap.proj i ∘ₗ M.mulVecLin = Fintype.linearCombination R (M i) := by
    ext v
    simp [Fintype.linearCombination_apply, mulVec, dotProduct, mul_comm]
  rw [he, Fintype.range_linearCombination]

end Matrix
