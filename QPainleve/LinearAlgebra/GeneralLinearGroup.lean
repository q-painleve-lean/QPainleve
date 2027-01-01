/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! # Conversions between invertible endomorphisms and linear equivalences -/

public section

namespace LinearMap.GeneralLinearGroup

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

@[simp] theorem toLinearEquiv_ofLinearEquiv (e : M ≃ₗ[R] M) :
    toLinearEquiv (ofLinearEquiv e) = e := by rfl

@[simp] theorem ofLinearEquiv_toLinearEquiv (g : GeneralLinearGroup R M) :
    ofLinearEquiv (toLinearEquiv g) = g := by rfl

end LinearMap.GeneralLinearGroup
