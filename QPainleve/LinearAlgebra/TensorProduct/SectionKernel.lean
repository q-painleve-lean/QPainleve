/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Base change of a kernel with relatively flat quotient

If a surjection of `A`-modules has target flat over the ground ring `R`, then pulling
the kernel back along any `R → S` gives the kernel of the pulled-back map. We use
the coefficient algebra `A ⊗[R] S` without any flatness condition on `S`.
-/

public noncomputable section

open scoped TensorProduct

namespace LinearMap

variable {R A M Q : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [AddCommGroup Q] [Module A Q] [Module R Q]
    [IsScalarTower R A Q] [Module.Flat R Q]
    (f : M →ₗ[A] Q) (hf : Function.Surjective f) (S : Type*) [Ring S] [Algebra R S]

/-- Pullback of a kernel whose quotient is flat over the base, as a linear equivalence
onto the actual kernel inside the new ambient module. -/
def kerBaseChangeEquivOfRestrictFlat (hf : Function.Surjective f) :
    (A ⊗[R] S) ⊗[A] f.ker ≃ₗ[A ⊗[R] S] (f.baseChange (A ⊗[R] S)).ker := by
  have hi := f.baseChange_ker_subtype_injective_of_surjective_of_flat (R := R) hf S
  rw [baseChange_eq_lTensor] at hi
  exact (f.ker.baseChangeEquivOfInjective hi).trans
    (LinearEquiv.ofEq _ _ (ker_baseChange_of_surjective _ f hf).symm)

/-- On pure tensors the kernel comparison is the original inclusion on the second
factor. -/
@[simp]
theorem kerBaseChangeEquivOfRestrictFlat_tmul (a : A ⊗[R] S) (x : f.ker) :
    ↑(kerBaseChangeEquivOfRestrictFlat f S hf (a ⊗ₜ[A] x)) = a ⊗ₜ[A] (x : M) := by
  simp [kerBaseChangeEquivOfRestrictFlat]

end LinearMap

namespace Submodule

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    (N : Submodule A M) [Module.Flat R (M ⧸ N)] (S : Type*) [Ring S] [Algebra R S]

/-- Pulling a relatively flat quotient back along the base preserves the submodule
as the full kernel of the pulled-back projection. Flatness of the quotient over
`R` suffices even when both rings in the coefficient square have zero-divisors. -/
def baseChangeQuotientKerEquiv :
    (A ⊗[R] S) ⊗[A] N ≃ₗ[A ⊗[R] S] (N.mkQ.baseChange (A ⊗[R] S)).ker :=
  (LinearEquiv.baseChange _ _ _ _ (LinearEquiv.ofEq _ _ N.ker_mkQ.symm)).trans
    (N.mkQ.kerBaseChangeEquivOfRestrictFlat S N.mkQ_surjective)

@[simp]
theorem baseChangeQuotientKerEquiv_tmul (a : A ⊗[R] S) (x : N) :
    ↑(baseChangeQuotientKerEquiv N S (a ⊗ₜ[A] x)) = a ⊗ₜ[A] (x : M) := by
  rw [baseChangeQuotientKerEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    LinearMap.kerBaseChangeEquivOfRestrictFlat_tmul]
  rfl

end Submodule
