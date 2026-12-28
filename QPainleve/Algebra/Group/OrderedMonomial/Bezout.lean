/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Group.OrderedMonomial.Basic
public import QPainleve.Algebra.Ring.UnimodularFiber
import Mathlib.Tactic.LinearCombination

/-!
# Bézout coordinates for an ordered pair of operators

For a pair satisfying Fz = pzF write G = z^(-a) F^m and
T = z^u F^v. The Bézout relation m u + a v = 1 gives coordinates
in which the first exponent is the degree along the ray.
All identities retain the central factors, including for negative
powers of either operator.
-/

public section

namespace MonomialFiber

variable {m a u v : ℤ}

variable {H : Type*} [Group H] {p z F : H}
    (hz : Commute p z) (hf : Commute p F) (h : F * z = p * z * F)

include hz hf h

/-- Replacing the pair of exponents by another with the same degree
amounts to right multiplication by a power of the degree-zero operator
and a central correction. -/
theorem ordered_shift (a m i j t : ℤ) :
    z ^ (i - a * t) * F ^ (j + m * t) =
      p ^ (m * a * (t * (t - 1) / 2) + j * a * t) *
        (z ^ i * F ^ j * (z ^ (-a) * F ^ m) ^ t) := by
  have he := hz.ordered_zpow_mul hf h i j (-a) m 1 t
  rw [zpow_one] at he
  rw [he, ← mul_assoc, ← zpow_add]
  ring_nf
  simp [sub_eq_add_neg, add_comm]

/-- Shearing the difference operator by a power of the variable changes
the corresponding ordered monomial by the displayed central factor. -/
theorem ordered_shear (i j k : ℤ) :
    z ^ (i - k * j) * (z ^ k * F) ^ j =
      p ^ (k * (j * (j - 1) / 2)) * (z ^ i * F ^ j) := by
  have he := hz.ordered_zpow hf h k 1 j
  rw [zpow_one, one_mul, one_mul] at he
  rw [he, ← mul_assoc, (hz.zpow_zpow _ _).symm.eq, mul_assoc,
    ← mul_assoc (z ^ _), ← zpow_add, sub_add_cancel]

variable (hb : m * u + a * v = 1)

include hb

/-- For any other Bézout solution there is a unique shift of exponents,
and the corresponding change of parameter includes a central factor.
Uniqueness concerns the exponent pair, even for nonfaithful actions. -/
theorem existsUnique_parameter_shift {u' v' : ℤ} (hb' : m * u' + a * v' = 1) :
    ∃! t : ℤ, u' = u - a * t ∧ v' = v + m * t ∧
      z ^ u' * F ^ v' = p ^ (m * a * (t * (t - 1) / 2) + v * a * t) *
        (z ^ u * F ^ v * (z ^ (-a) * F ^ m) ^ t) := by
  obtain ⟨t, ⟨rfl, rfl⟩, ht⟩ := (degree_eq_iff hb).mp (hb.trans hb'.symm)
  exact ⟨t, ⟨rfl, rfl, ordered_shift hz hf h a m u v t⟩, fun s hs ↦ ht s ⟨hs.1, hs.2.1⟩⟩

/-- Degree zero and degree one commute up to exactly the original parameter. -/
theorem turn_mul_parameter :
    z ^ (-a) * F ^ m * (z ^ u * F ^ v) = p * (z ^ u * F ^ v * (z ^ (-a) * F ^ m)) := by
  rw [hz.ordered_comm hf h, mul_neg, sub_neg_eq_add, mul_comm v a, hb, zpow_one]

/-- Every monomial has a unique displacement from its degree power of T.
Here the complementary exponent is written explicitly. -/
theorem parameter_mul_turn (i j : ℤ) :
    let r := m * i + a * j
    let s := u * j - v * i
    (z ^ u * F ^ v) ^ r * (z ^ (-a) * F ^ m) ^ s =
      p ^ (v * u * (r * (r - 1) / 2) + m * -a * (s * (s - 1) / 2) + v * r * (-a * s)) *
        (z ^ i * F ^ j) := by
  have H := Module.Basis.det_vecCons_fin_two_smul_eq_sub
    (Module.Basis.finTwoProd ℤ) (u, v) (-a, m) (i, j)
  simp only [Module.Basis.det_finTwoProd_apply, mul_neg, sub_neg_eq_add, mul_comm u m,
    mul_comm v a, hb, one_smul, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at H
  have hi : u * (m * i + a * j) + -a * (u * j - v * i) = i := by
    linear_combination -H.1
  have hj : v * (m * i + a * j) + m * (u * j - v * i) = j := by
    linear_combination -H.2
  dsimp only
  rw [hz.ordered_zpow_mul hf h, hi, hj]

/-- The mth power of the parameter is z times the vth power of the turn,
with the central factor determined by the two power formulas. -/
theorem parameter_zpow :
    (z ^ u * F ^ v) ^ m =
      p ^ (v * u * (m * (m - 1) / 2) + m * a * (v * (v - 1) / 2)) *
        (z * (z ^ (-a) * F ^ m) ^ v) := by
  have he := ordered_shift hz hf h a m 1 0 v
  rw [zpow_one, zpow_zero, mul_one, zero_add, zero_mul, zero_mul, add_zero,
    show 1 - a * v = u * m by linear_combination -hb, mul_comm m v] at he
  rw [hz.ordered_zpow hf h, he, ← mul_assoc, ← zpow_add]

end MonomialFiber
