/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Scalar extension of quotients to an arbitrary algebra -/

public noncomputable section

open TensorProduct LinearMap

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Type*) [Ring S] [Algebra R S]

/-- Scalar extension of a quotient by a submodule, linear over the new
coefficient ring even for a noncommutative algebra. -/
def baseChangeQuotientEquiv (P : Submodule R M) :
    S ⊗[R] (M ⧸ P) ≃ₗ[S] (S ⊗[R] M) ⧸ P.baseChange S :=
  (quotKerEquivOfSurjective _ (baseChange_surjective S P.mkQ_surjective)).symm.trans
    (quotEquivOfEq _ _ (by rw [ker_baseChange_of_surjective S _ P.mkQ_surjective, ker_mkQ]))

@[simp] theorem baseChangeQuotientEquiv_tmul_mk (P : Submodule R M) (s : S) (x : M) :
    baseChangeQuotientEquiv S P (s ⊗ₜ[R] Quotient.mk x) = Quotient.mk (s ⊗ₜ[R] x) := by
  rw [baseChangeQuotientEquiv, LinearEquiv.trans_apply, ← mkQ_apply, ← baseChange_tmul,
    quotKerEquivOfSurjective_symm_apply]
  rfl

end Submodule
