/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Transport of kernels along the other tensor factor
-/

public section

namespace LinearMap

variable {R M N S T : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid S] [Module R S] [AddCommMonoid T] [Module R T]

/-- Every linear map on the coefficient module carries solutions of `d ⊗ id`
to solutions with the new coefficients. -/
theorem lTensor_mem_ker_rTensor (d : M →ₗ[R] N) (f : S →ₗ[R] T) {x : TensorProduct R M S}
    (hx : x ∈ ker (d.rTensor S)) : f.lTensor M x ∈ ker (d.rTensor T) := by
  rw [mem_ker, ← lTensor_rTensor_comm, mem_ker.mp hx, map_zero]

end LinearMap
