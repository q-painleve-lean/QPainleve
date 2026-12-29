/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Exact

/-! # Finiteness along chains of linear maps -/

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

/-- Finite kernels propagate finite generation along a chain of maps pointing
toward the initial vertex. No reverse maps or endomorphisms are needed. -/
theorem finite_vertex_of_finite_ker {n : ℕ} [IsNoetherianRing R]
    {V : Fin (n + 1) → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (f : ∀ i : Fin n, V i.succ →ₗ[R] V i.castSucc) [Module.Finite R (V 0)]
    (hk : ∀ i, Module.Finite R (ker (f i))) (j : Fin (n + 1)) :
    Module.Finite R (V j) := by
  induction j using Fin.induction with
  | zero => infer_instance
  | succ i ih =>
    have := hk i
    exact Module.Finite.of_exact (f i).exact_subtype_rangeRestrict (f i).surjective_rangeRestrict

end LinearMap
