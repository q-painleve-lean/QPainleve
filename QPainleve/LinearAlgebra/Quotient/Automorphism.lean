/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Quotient automorphisms preserving a submodule after restriction of scalars -/

public noncomputable section

open scoped Pointwise

namespace Submodule

variable {R S M : Type*} [Ring R] [Ring S] [SMul R S] [AddCommGroup M]
    [Module R M] [Module S M] [IsScalarTower R S M]
    (P : Submodule S M) (g : M ≃ₗ[R] M) (hg : g • P.restrictScalars R = P.restrictScalars R)

/-- An automorphism over the smaller ring acts on the quotient by a stable
submodule over the larger ring, without a linearity assumption over that ring. -/
def quotientAut : (M ⧸ P) ≃ₗ[R] (M ⧸ P) :=
  let e := Quotient.restrictScalarsEquiv R P
  e.symm.trans ((Quotient.equiv _ _ g hg).trans e)

@[simp] theorem quotientAut_mk (x : M) :
    P.quotientAut g hg (Quotient.mk x) = Quotient.mk (g x) := by rfl

theorem quotientAut_unique (u : (M ⧸ P) ≃ₗ[R] (M ⧸ P))
    (hu : ∀ x, u (P.mkQ x) = P.mkQ (g x)) : u = P.quotientAut g hg := by
  ext x
  obtain ⟨y, rfl⟩ := P.mkQ_surjective x
  rw [hu, mkQ_apply, mkQ_apply, quotientAut_mk]

variable (h : M ≃ₗ[R] M) (hh : h • P.restrictScalars R = P.restrictScalars R)

/-- Inducing automorphisms on the quotient preserves multiplication. -/
theorem quotientAut_mul :
    P.quotientAut (g * h) (by rw [mul_smul, hh, hg]) =
      P.quotientAut g hg * P.quotientAut h hh := by
  symm
  apply quotientAut_unique
  intro x
  simp only [mul_apply_eq_comp, mkQ_apply, quotientAut_mk]

/-- Equality of operators can be used before or after passage to the quotient. -/
theorem quotientAut_congr (e : g = h) : P.quotientAut g hg = P.quotientAut h hh := by
  subst h
  rfl

end Submodule
