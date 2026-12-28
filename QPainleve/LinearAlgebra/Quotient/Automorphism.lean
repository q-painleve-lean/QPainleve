/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.FixedSubmodule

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
    MulAction.stabilizer (M ≃ₗ[R] M) (P.restrictScalars R) →* ((M ⧸ P) ≃ₗ[R] (M ⧸ P)) where
  toFun g :=
    let e := Quotient.restrictScalarsEquiv R P
    e.symm.trans ((LinearEquiv.reduce (P.restrictScalars R) g).trans e)
  map_one' := by
    ext x
    obtain ⟨y, rfl⟩ := P.mkQ_surjective x
    rfl
  map_mul' _ _ := by
    ext x
    obtain ⟨y, rfl⟩ := P.mkQ_surjective x
    rfl

variable (g : MulAction.stabilizer (M ≃ₗ[R] M) (P.restrictScalars R))

@[simp] theorem quotientAut_mk (x : M) :
    P.quotientAut R g (Quotient.mk x) = Quotient.mk (g.val x) := by rfl

theorem quotientAut_unique (u : (M ⧸ P) ≃ₗ[R] (M ⧸ P))
    (hu : ∀ x, u (P.mkQ x) = P.mkQ (g.val x)) : u = P.quotientAut R g := by
  ext x
  obtain ⟨y, rfl⟩ := P.mkQ_surjective x
  rw [hu, mkQ_apply, mkQ_apply, quotientAut_mk]

@[simp] theorem quotientAut_symm_mk (x : M) :
    (P.quotientAut R g).symm (Quotient.mk x) = Quotient.mk (g.val.symm x) := by rfl

end Submodule
