/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
import QPainleve.LinearAlgebra.Quotient.Subquotient.Pointwise

/-! # Intervals between translates of scalar flags -/

public section

open scoped Pointwise

namespace Submodule.IsScalarFlag

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}
    {T : Module.End R M} {c : Fin r → R} {d : Fin r → ℕ} {e : M ≃ₗ[R] M}
    {L : Submodule R M} {C : Fin (r + 1) → Submodule R M}
    (H : IsScalarFlag T c d (e • L) L C)

include H

/-- All intervals between a flag stage and a nonnegative parameter
translate of another stage are finite projective over the coefficients. -/
theorem finite_projective_subquotient_pow_smul (i j : Fin (r + 1)) (k : ℕ) :
    Module.Finite R ((C i).Subquotient (e ^ k • C j)) ∧
      Module.Projective R ((C i).Subquotient (e ^ k • C j)) := by
  cases k with
  | zero =>
    rw [pow_zero, one_smul]
    exact H.finite_projective_subquotient i j
  | succ k =>
    have hstep := H.finite_projective_subquotient (Fin.last r) 0
    rw [H.first, H.last] at hstep
    obtain ⟨_, _⟩ := hstep
    have step := (H.mem_Icc 0).1.trans (H.mem_Icc 0).2
    have hle := pow_smul_le step k
    have := Submodule.finite_subquotient_pow_smul step k
    have := Submodule.projective_subquotient_pow_smul step k
    have hj := H.finite_projective_subquotient (Fin.last r) j
    rw [H.last] at hj
    obtain ⟨_, _⟩ := hj
    have := finite_subquotient_smul (e ^ k) L (C j)
    have := projective_subquotient_smul (e ^ k) L (C j)
    have hlow := smul_mono_right (e ^ k) (H.mem_Icc j).2
    have := finite_subquotient_trans (R := R) hle hlow
    have := projective_subquotient_trans (R := R) hle hlow
    have := finite_subquotient_smul e L (e ^ k • C j)
    have := projective_subquotient_smul e L (e ^ k • C j)
    have hi := H.finite_projective_subquotient i 0
    rw [H.first] at hi
    obtain ⟨_, _⟩ := hi
    have hu := (H.mem_Icc i).1
    have hd := smul_mono_right e (hlow.trans hle)
    rw [pow_succ', mul_smul]
    exact ⟨finite_subquotient_trans hu hd, projective_subquotient_trans hu hd⟩

end Submodule.IsScalarFlag
