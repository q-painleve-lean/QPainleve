/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.FixedSubmodule
public import TauCeti.Algebra.Module.Equiv.AutCongr

/-! # Quotient automorphisms preserving a submodule after restriction of scalars -/

public noncomputable section

open scoped Pointwise

namespace Submodule

variable {R S M : Type*} [Ring R] [Ring S] [SMul R S] [AddCommGroup M]
    [Module R M] [Module S M] [IsScalarTower R S M]
    (P : Submodule S M)

/-- Transport the stabilizer action on the restricted submodule's quotient to
the quotient by the original submodule. -/
def quotientAut (R : Type*) [Ring R] [SMul R S] [Module R M] [IsScalarTower R S M] :
    MulAction.stabilizer (M ≃ₗ[R] M) (P.restrictScalars R) →* ((M ⧸ P) ≃ₗ[R] (M ⧸ P)) :=
  (Quotient.restrictScalarsEquiv R P).autCongr.toMonoidHom.comp
    (LinearEquiv.reduce (P.restrictScalars R))

variable (g : MulAction.stabilizer (M ≃ₗ[R] M) (P.restrictScalars R))

@[simp] theorem quotientAut_mk (x : M) :
    P.quotientAut R g (Quotient.mk x) = Quotient.mk (g.val x) := by
  simp [quotientAut]

@[simp] theorem quotientAut_symm_mk (x : M) :
    (P.quotientAut R g).symm (Quotient.mk x) = Quotient.mk (g.val.symm x) := by
  change (P.quotientAut R g)⁻¹ (Quotient.mk x) = _
  rw [← map_inv, quotientAut_mk]
  rfl

end Submodule
