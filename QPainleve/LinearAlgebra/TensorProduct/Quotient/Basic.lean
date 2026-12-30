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

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Type*) [Ring S] [Algebra R S]

/-- Scalar extension of a quotient by a submodule, linear over the new
coefficient ring even for a noncommutative algebra. -/
def quotientBaseChangeEquiv (P : Submodule R M) :
    S ⊗[R] (M ⧸ P) ≃ₗ[S] (S ⊗[R] M) ⧸ P.baseChange S :=
  (quotKerEquivOfSurjective _ (baseChange_surjective S P.mkQ_surjective)).symm.trans
    (Submodule.quotEquivOfEq _ _ (by
      rw [ker_baseChange_of_surjective S _ P.mkQ_surjective, Submodule.ker_mkQ]))

@[simp] theorem quotientBaseChangeEquiv_tmul_mk (P : Submodule R M) (s : S) (x : M) :
    quotientBaseChangeEquiv S P (s ⊗ₜ[R] Quotient.mk x) = Quotient.mk (s ⊗ₜ[R] x) := by
  rw [quotientBaseChangeEquiv, LinearEquiv.trans_apply, ← Submodule.mkQ_apply,
    ← baseChange_tmul, quotKerEquivOfSurjective_symm_apply]
  rfl

/-- The comparison carries the extended quotient projection to the quotient projection. -/
theorem quotientBaseChangeEquiv_comp_mkQ (P : Submodule R M) :
    (quotientBaseChangeEquiv S P).toLinearMap ∘ₗ P.mkQ.baseChange S = (P.baseChange S).mkQ := by
  ext x
  simp

@[simp] theorem quotientBaseChangeEquiv_symm_mk (P : Submodule R M) (y : S ⊗[R] M) :
    (quotientBaseChangeEquiv S P).symm (Quotient.mk y) = P.mkQ.baseChange S y := by
  rw [LinearEquiv.symm_apply_eq]
  exact (LinearMap.congr_fun (quotientBaseChangeEquiv_comp_mkQ S P) y).symm

end Submodule
