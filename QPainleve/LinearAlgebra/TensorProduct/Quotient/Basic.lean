/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-! # Scalar extension of quotients to an arbitrary algebra -/

public noncomputable section

open TensorProduct LinearMap

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (S : Type*) [Ring S] [Algebra R S]

/-- Cokernel comparison over any coefficient algebra, with a chosen representative
of the range. This allows both a quotient and a diagonal to use the same comparison. -/
def cokernelBaseChangeEquivOfRange (f : M →ₗ[R] N) (P : Submodule R N) (h : range f = P) :
    S ⊗[R] (N ⧸ P) ≃ₗ[S] (S ⊗[R] N) ⧸ range (f.baseChange S) :=
  (quotKerEquivOfSurjective _ (baseChange_surjective S P.mkQ_surjective)).symm.trans
    (Submodule.quotEquivOfEq _ _ (by
      rw [ker_baseChange_of_surjective S _ P.mkQ_surjective, Submodule.ker_mkQ,
        range_baseChange, h]))

@[simp] theorem cokernelBaseChangeEquivOfRange_tmul (f : M →ₗ[R] N) (P : Submodule R N)
    (h : range f = P) (s : S) (x : N) :
    cokernelBaseChangeEquivOfRange S f P h (s ⊗ₜ[R] Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (s ⊗ₜ[R] x) := by
  rw [cokernelBaseChangeEquivOfRange, LinearEquiv.trans_apply, ← Submodule.mkQ_apply,
    ← baseChange_tmul, quotKerEquivOfSurjective_symm_apply]
  rfl

end LinearMap

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Type*) [Ring S] [Algebra R S]

/-- Scalar extension of a quotient by a submodule, linear over the new
coefficient ring even for a noncommutative algebra. -/
def baseChangeQuotientEquiv (P : Submodule R M) :
    S ⊗[R] (M ⧸ P) ≃ₗ[S] (S ⊗[R] M) ⧸ P.baseChange S :=
  (cokernelBaseChangeEquivOfRange S P.subtype P (range_subtype _)).trans
    (quotEquivOfEq _ _ (by rw [LinearMap.range_baseChange, range_subtype]))

@[simp] theorem baseChangeQuotientEquiv_tmul_mk (P : Submodule R M) (s : S) (x : M) :
    baseChangeQuotientEquiv S P (s ⊗ₜ[R] Quotient.mk x) = Quotient.mk (s ⊗ₜ[R] x) := by
  rw [baseChangeQuotientEquiv, LinearEquiv.trans_apply, cokernelBaseChangeEquivOfRange_tmul,
    quotEquivOfEq_mk]

/-- The comparison carries the extended quotient projection to the quotient projection. -/
theorem baseChangeQuotientEquiv_comp_mkQ (P : Submodule R M) :
    (baseChangeQuotientEquiv S P).toLinearMap ∘ₗ P.mkQ.baseChange S = (P.baseChange S).mkQ := by
  ext x
  simp

end Submodule
