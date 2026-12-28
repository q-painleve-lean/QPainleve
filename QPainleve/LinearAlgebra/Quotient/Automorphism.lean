/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.GroupAction.FixedPoints
import TauCeti.Algebra.Group.Action.Pow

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

/-- The identity on the ambient module induces the identity on the quotient. -/
@[simp] theorem quotientAut_one :
    P.quotientAut (1 : M ≃ₗ[R] M) (one_smul _ _) = 1 :=
  (P.quotientAut_unique _ _ _ (fun _ ↦ rfl)).symm

/-- An integral power induces the corresponding power on the quotient. -/
@[simp] theorem quotientAut_zpow (n : ℤ) :
    P.quotientAut (g ^ n) (MulAction.mem_fixedBy_zpow (g := g)
      (a := P.restrictScalars R) hg n) = P.quotientAut g hg ^ n := by
  symm
  apply quotientAut_unique
  intro x
  exact (TauCeti.apply_zpow_smul (f := P.mkQ) (a := g) (b := P.quotientAut g hg)
    (fun y ↦ (P.quotientAut_mk g hg y).symm) n x).symm

/-- Passing to the quotient preserves inverses. -/
@[simp] theorem quotientAut_inv :
    P.quotientAut g⁻¹ (inv_smul_eq_iff.mpr hg.symm) = (P.quotientAut g hg)⁻¹ := by
  simpa only [zpow_neg_one] using P.quotientAut_zpow g hg (-1)

@[simp] theorem quotientAut_symm_mk (x : M) :
    (P.quotientAut g hg).symm (Quotient.mk x) = Quotient.mk (g.symm x) := by
  change (P.quotientAut g hg)⁻¹ (Quotient.mk x) = Quotient.mk (g⁻¹ x)
  rw [← quotientAut_inv, quotientAut_mk]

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

/-- Commuting automorphisms induce commuting actions on any common stable quotient. -/
theorem Commute.quotientAut {R S M : Type*} [Ring R] [Ring S] [SMul R S] [AddCommGroup M]
    [Module R M] [Module S M] [IsScalarTower R S M]
    {g h : M ≃ₗ[R] M} (e : Commute g h) (P : Submodule S M)
    (hg : g • P.restrictScalars R = P.restrictScalars R)
    (hh : h • P.restrictScalars R = P.restrictScalars R) :
    Commute (P.quotientAut g hg) (P.quotientAut h hh) := by
  change _ * _ = _ * _
  rw [← Submodule.quotientAut_mul, ← Submodule.quotientAut_mul]
  exact P.quotientAut_congr _ _ _ _ e.eq
