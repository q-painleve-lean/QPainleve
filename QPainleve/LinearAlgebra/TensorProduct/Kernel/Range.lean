/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-! # Kernels when a coefficient extension preserves the range inclusion -/

public section

namespace LinearMap

/-- It suffices that this one coefficient extension preserve the inclusion
of the range. Neither the algebra nor the cokernel needs to be flat. -/
theorem ker_baseChange_of_injective_lTensor_range {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (S : Type*) [Ring S] [Algebra R S] (f : M →ₗ[R] N)
    (hi : Function.Injective ((range f).subtype.lTensor S)) :
    ker (f.baseChange S) = (ker f).baseChange S := by
  have h : Function.Injective ((range f).subtype.baseChange S) := by
    rw [baseChange_eq_lTensor]
    exact hi
  rw [← f.subtype_comp_rangeRestrict, baseChange_comp, ker_comp_of_ker_eq_bot _ (ker_eq_bot.2 h),
    ker_baseChange_of_surjective S _ f.surjective_rangeRestrict, ker_comp_of_ker_eq_bot _
      (range f).ker_subtype]

end LinearMap
