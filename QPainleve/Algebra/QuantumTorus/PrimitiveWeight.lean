/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.IntegralTwist
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Normalization of primitive quantum torus characters
-/

public section

namespace QPainleve.IntegralTorus

variable {a m : ℤ}

/-- The parity correction is one on a primitive character. -/
theorem ε_of_isCoprime (h : IsCoprime a m) : ε (a, m) = 1 := by
  rw [ε_def, ite_eq_right]
  rintro ⟨ha, hm⟩
  have hd := h.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero ha) (Int.dvd_of_emod_eq_zero hm)
  exact (by decide : ¬IsUnit (2 : ℤ)) hd

/-- At the origin the torus normalization cancels the carry in a full turn. -/
theorem weight_neg_fst_of_isCoprime (h : IsCoprime a m) :
    weight (-a, m) = -((a - 1) * (m - 1) / 2) := by
  have he := twice_weight (-a, m)
  rw [ε_of_isCoprime h.neg_left] at he
  dsimp only at he
  ring_nf at he ⊢
  omega

/-- At infinity the opposite character contributes the degree shift m − 1
before taking the normalized inverse. -/
theorem weight_of_isCoprime (h : IsCoprime a m) :
    weight (a, m) = (a - 1) * (m - 1) / 2 + m - 1 := by
  have he := twice_weight (a, m)
  rw [ε_of_isCoprime h] at he
  dsimp only at he
  ring_nf at he ⊢
  omega

/-- The eigenvalue of the opposite character includes the parity correction. -/
theorem apply_Z_neg_of_eigen {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {q t : Rˣ} (ρ : Torus q →ₐ[R] Module.End R M) {v : ℤ × ℤ} {x : M}
    (h : ρ (Z q v) x = (t : R) • x) :
    ρ (Z q (-v)) x = (↑(q ^ (-ε v) * t⁻¹) : R) • x := by
  have he := congrArg (fun z ↦ ρ z x) (Z_mul q (-v) (- -v))
  rw [map_mul, mul_apply_eq_comp, twist_neg, ε_neg, add_neg_cancel, Z_zero, map_smul,
    map_one, LinearMap.smul_apply, one_apply_eq_self, neg_neg, h, map_smul] at he
  rw [mul_comm, Units.val_mul, mul_smul, ← he, ← mul_smul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_smul]

end QPainleve.IntegralTorus
