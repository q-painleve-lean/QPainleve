/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Exact
import TauCeti.RingTheory.Finiteness.Finsupp

/-! # Finiteness of modules and cokernels from exact sequences -/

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

/-- When the second map has finite kernel over a Noetherian ring, the
composite has finite cokernel exactly when both maps do. -/
theorem finite_quotient_range_comp_iff
    {R M N W : Type*} [Ring R] [IsNoetherianRing R]
    [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup W] [Module R W]
    (f : M →ₗ[R] N) (g : N →ₗ[R] W)
    [Module.Finite R (ker g)] :
    Module.Finite R (W ⧸ range (g ∘ₗ f)) ↔
      Module.Finite R (N ⧸ range f) ∧ Module.Finite R (W ⧸ range g) := by
  let := Module.addCommMonoidToAddCommGroup R (M := M)
  constructor
  · intro h
    exact ⟨f.finite_cokernel_of_comp g, Module.Finite.of_surjective _
      (Submodule.factor_surjective (range_comp_le_range f g))⟩
  · rintro ⟨hf, hg⟩
    exact Module.Finite.quotient_range_comp f g

/-- In a sequence of linear maps from each vertex to its predecessor, finite kernels
and a finitely generated initial module imply that every vertex is finitely generated. -/
theorem finite_of_forall_finite_ker {n : ℕ} {K : Type*} [Ring K] [IsNoetherianRing K]
    {V : Fin (n + 1) → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [Module.Finite K (V 0)]
    (forward : ∀ i : Fin n, V i.succ →ₗ[K] V i.castSucc)
    (hk : ∀ i, Module.Finite K (ker (forward i))) (j : Fin (n + 1)) :
    Module.Finite K (V j) := by
  induction j using Fin.induction with
  | zero => infer_instance
  | succ i ih =>
    have := hk i
    exact Module.Finite.of_exact (forward i).exact_subtype_rangeRestrict
      (forward i).surjective_rangeRestrict

end LinearMap
