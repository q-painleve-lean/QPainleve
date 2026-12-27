/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Transport of submodules under scalar extension

Taking images in a scalar extension commutes with the action of a linear automorphism.
-/

public noncomputable section

open scoped Pointwise

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (S : Type*) [Semiring S] [Algebra R S]

/-- The submodule image in an arbitrary scalar extension commutes with linear
automorphisms, with no flatness assumption. -/
theorem Submodule.baseChange_linearEquiv_smul (F : M ≃ₗ[R] M) (L : Submodule R M) :
    (F • L).baseChange S = F.baseChange R S M M • L.baseChange S := by
  rw [Submodule.pointwise_smul_def, Submodule.baseChange_map]
  rfl
