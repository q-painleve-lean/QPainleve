/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
import TauCeti.LinearAlgebra.TensorProduct.Prod

/-! # Simultaneous linear equations after scalar extension -/

public section

open scoped TensorProduct

namespace LinearMap

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- After any scalar extension, a pair of equations vanishes exactly
when its two components vanish separately. -/
@[simp]
theorem prod_baseChange_apply_eq_zero_iff (d : M →ₗ[R] N) (a : M →ₗ[R] P)
    (S : Type*) [Semiring S] [Algebra R S] (x : S ⊗[R] M) :
    (d.prod a).baseChange S x = 0 ↔ d.baseChange S x = 0 ∧ a.baseChange S x = 0 := by
  rw [← (TensorProduct.prodRight R S S N P).injective.eq_iff, map_zero,
    baseChange_eq_lTensor, TensorProduct.prodRight_lTensor_prod, Prod.mk_eq_zero,
    ← baseChange_eq_lTensor, ← baseChange_eq_lTensor]

end LinearMap
