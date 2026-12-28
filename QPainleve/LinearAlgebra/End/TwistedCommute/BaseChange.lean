/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Scalar extension of twisted commutation -/

public section

namespace LinearMap

open Module TensorProduct

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {B U : Module.End R M} {q : R}

/-- Twisted commutation persists on the whole extended module. -/
theorem twisted_commute_baseChange (S : Type*) [Semiring S] [Algebra R S]
    (h : ∀ x, B (U x) = q • U (B x)) (x : S ⊗[R] M) :
    B.baseChange S (U.baseChange S x) = algebraMap R S q • U.baseChange S (B.baseChange S x) := by
  rw [algebraMap_smul, ← comp_apply, ← comp_apply, ← baseChange_comp, ← baseChange_comp,
    show B ∘ₗ U = q • (U ∘ₗ B) from LinearMap.ext h, baseChange_smul, LinearMap.smul_apply]

end LinearMap
