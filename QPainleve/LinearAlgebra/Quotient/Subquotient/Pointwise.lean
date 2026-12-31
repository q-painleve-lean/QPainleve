/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic
public import Mathlib.Algebra.Module.Submodule.Pointwise

/-! # Finite projective intervals under translation and iteration -/

public section

open scoped Pointwise

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Translating both ends of a finite projective interval preserves
finiteness and projectivity. -/
theorem finite_projective_subquotient_smul (e : M ≃ₗ[R] M) (P Q : Submodule R M)
    [Module.Finite R (P.Subquotient Q)] [Module.Projective R (P.Subquotient Q)] :
    Module.Finite R ((e • P).Subquotient (e • Q)) ∧
      Module.Projective R ((e • P).Subquotient (e • Q)) := by
  let g : P.Subquotient Q ≃ₗ[R] (e • P).Subquotient (e • Q) := Subquotient.congr e rfl rfl
  exact ⟨Module.Finite.equiv g, Module.Projective.of_equiv g⟩

/-- A finite projective first quotient gives finite projective quotients
by every positive power of the parameter. -/
theorem finite_projective_subquotient_pow_smul {e : M ≃ₗ[R] M} {P : Submodule R M}
    (h : e • P ≤ P) [Module.Finite R (P.Subquotient (e • P))]
    [Module.Projective R (P.Subquotient (e • P))] (k : ℕ) :
    e ^ k • P ≤ P ∧ Module.Finite R (P.Subquotient (e ^ k • P)) ∧
      Module.Projective R (P.Subquotient (e ^ k • P)) := by
  let L : ℕ → Submodule R M := fun i ↦ e ^ i • P
  have hle (i : ℕ) (_ : i < k) : L (i + 1) ≤ L i := by
    simpa only [L, pow_succ, mul_smul] using smul_mono_right (e ^ i) h
  have hs (i : ℕ) : Module.Finite R ((L i).Subquotient (L (i + 1))) ∧
      Module.Projective R ((L i).Subquotient (L (i + 1))) := by
    have hsucc : L (i + 1) = e ^ i • e • P := by simp only [L, pow_succ, mul_smul]
    rw [hsucc]
    exact finite_projective_subquotient_smul (e ^ i) P (e • P)
  obtain ⟨hl, hf⟩ := finite_subquotient_flag (R := R) L k hle fun i _ ↦ (hs i).1
  have hp := (projective_subquotient_flag (R := R) L k hle fun i _ ↦ (hs i).2).2
  have hz : L 0 = P := by simp only [L, pow_zero, one_smul]
  rw [hz] at hl hf hp
  exact ⟨hl, hf, hp⟩

end Submodule
