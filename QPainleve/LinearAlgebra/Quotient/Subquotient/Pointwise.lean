/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic

/-! # Finiteness and projectivity of translated intervals -/

public section

open scoped Pointwise

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Translating both endpoints preserves finite generation. -/
theorem finite_subquotient_smul (e : M ≃ₗ[R] M) (P Q : Submodule R M)
    [Module.Finite R (P.Subquotient Q)] :
    Module.Finite R ((e • P).Subquotient (e • Q)) :=
  Module.Finite.equiv (Subquotient.congr (p := P) (q := Q) e rfl rfl)

/-- Translating both endpoints preserves projectivity. -/
theorem projective_subquotient_smul (e : M ≃ₗ[R] M) (P Q : Submodule R M)
    [Module.Projective R (P.Subquotient Q)] :
    Module.Projective R ((e • P).Subquotient (e • Q)) :=
  Module.Projective.of_equiv (Subquotient.congr (p := P) (q := Q) e rfl rfl)

variable {e : M ≃ₗ[R] M} {P : Submodule R M} (h : e • P ≤ P)

include h

private theorem pow_smul_step (i : ℕ) : e ^ (i + 1) • P ≤ e ^ i • P := by
  rw [pow_succ, mul_smul]
  exact smul_mono_right _ h

/-- Finite generation of the first quotient suffices for every power. -/
theorem finite_subquotient_pow_smul [Module.Finite R (P.Subquotient (e • P))] (k : ℕ) :
    Module.Finite R (P.Subquotient (e ^ k • P)) := by
  have hf := (finite_subquotient_flag (R := R) (fun i ↦ e ^ i • P) k
    (fun i _ ↦ pow_smul_step h i) fun i _ ↦ by
      rw [pow_succ, mul_smul]
      exact finite_subquotient_smul (e ^ i) P (e • P)).2
  rw [show e ^ (0 : ℕ) • P = P by rw [pow_zero, one_smul]] at hf
  exact hf

/-- Projectivity of the first quotient suffices for every power. -/
theorem projective_subquotient_pow_smul [Module.Projective R (P.Subquotient (e • P))] (k : ℕ) :
    Module.Projective R (P.Subquotient (e ^ k • P)) := by
  have hp := (projective_subquotient_flag (R := R) (fun i ↦ e ^ i • P) k
    (fun i _ ↦ pow_smul_step h i) fun i _ ↦ by
      rw [pow_succ, mul_smul]
      exact projective_subquotient_smul (e ^ i) P (e • P)).2
  rw [show e ^ (0 : ℕ) • P = P by rw [pow_zero, one_smul]] at hp
  exact hp

end Submodule
