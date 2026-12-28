/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Exact

/-! # Finiteness of cokernels under composition -/

public section

namespace LinearMap

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The cokernel is finite when both the comparison kernel and the image
of the induced map on cokernels are finite. -/
theorem finite_cokernel_of_comp
    {N W : Type*} [AddCommGroup N] [Module R N] [AddCommGroup W] [Module R W]
    (f : M →ₗ[R] N) (p : N →ₗ[R] W)
    [Module.Finite R (ker p)] [Module.Finite R (LinearMap.range (f.cokerToCokerComp p))] :
    Module.Finite R (N ⧸ LinearMap.range f) := by
  exact Module.Finite.of_exact (f.exact_kerToCoker_cokerToCokerComp p).rangeRestrict
    (surjective_rangeRestrict _)

end LinearMap
