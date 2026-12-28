/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Group.Commute
public import QPainleve.GroupTheory.Commutator.IntegralPowers

/-! # Ordered monomials with a central commutation factor -/

public section

open scoped commutatorElement

namespace Commute

/-- Rescaling both generators factors their powers out of an ordered monomial.
The two scaling elements need not commute with each other. -/
theorem ordered_rescale {G : Type*} [Group G] {b c z F : G}
    (hbz : Commute b z) (hcF : Commute c F) (hcz : Commute c z) (i j : ℤ) :
    (b * z) ^ i * (c * F) ^ j = (b ^ i * c ^ j) * (z ^ i * F ^ j) := by
  rw [hbz.mul_zpow, hcF.mul_zpow, (hcz.zpow_zpow j i).symm.mul_mul_mul_comm]

variable {G : Type*} [Group G] {p z F : G}
    (hz : Commute p z) (hf : Commute p F) (h : F * z = p * z * F)

include hz hf h

/-- Multiply two ordered monomials, keeping the central power on the left. -/
theorem ordered_mul (i j k l : ℤ) :
    z ^ i * F ^ j * (z ^ k * F ^ l) = p ^ (j * k) * (z ^ (i + k) * F ^ (j + l)) := by
  rw [← mul_assoc, mul_assoc (z ^ i), hz.zpow_mul_zpow_of_mul_eq hf h,
    ← mul_assoc, ← mul_assoc, (hz.zpow_zpow _ _).symm.eq, zpow_add, zpow_add]
  simp only [mul_assoc]

/-- The factor on exchanging ordered monomials is determined by their
signed determinant. -/
theorem ordered_comm (i j k l : ℤ) :
    z ^ i * F ^ j * (z ^ k * F ^ l) =
      p ^ (j * k - l * i) * (z ^ k * F ^ l * (z ^ i * F ^ j)) := by
  rw [hz.ordered_mul hf h, hz.ordered_mul hf h, ← mul_assoc (p ^ (_ - _)),
    ← zpow_add, sub_add_cancel,
    add_comm i k, add_comm j l]

/-- Collect all factors of an integer power of an ordered monomial. -/
theorem ordered_zpow (i j n : ℤ) :
    (z ^ i * F ^ j) ^ n =
      p ^ (j * i * (n * (n - 1) / 2)) * (z ^ (i * n) * F ^ (j * n)) := by
  have hc : ⁅F ^ j, z ^ i⁆ = p ^ (j * i) :=
    commutatorElement_eq_iff_mul_eq.mpr (hz.zpow_mul_zpow_of_mul_eq hf h j i)
  have he := Commute.mul_zpow_eq_zpow_mul_zpow_mul_commutatorElement_zpow
    (a := z ^ i) (b := F ^ j)
    (by rw [hc]; exact (hz.zpow_zpow _ _).symm)
    (by rw [hc]; exact (hf.zpow_zpow _ _).symm) n
  rw [he, hc, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    ((hz.zpow_zpow _ _).mul_right (hf.zpow_zpow _ _)).eq]

/-- Collect a product of two powered monomials. The first two terms in
the exponent come from the separate powers and the last from reordering. -/
theorem ordered_zpow_mul (i j k l r s : ℤ) :
    (z ^ i * F ^ j) ^ r * (z ^ k * F ^ l) ^ s =
      p ^ (j * i * (r * (r - 1) / 2) + l * k * (s * (s - 1) / 2) + j * r * (k * s)) *
        (z ^ (i * r + k * s) * F ^ (j * r + l * s)) := by
  rw [hz.ordered_zpow hf h, hz.ordered_zpow hf h,
    ((hz.zpow_zpow _ _).mul_right (hf.zpow_zpow _ _)).symm.mul_mul_mul_comm,
    hz.ordered_mul hf h, ← mul_assoc, ← zpow_add, ← zpow_add]

end Commute

namespace MonomialFiber

variable {H : Type*} [Group H] {p z F : H}
    (hz : Commute p z) (hf : Commute p F) (h : F * z = p * z * F)

include hz hf h

/-- Shearing the difference operator by a power of the variable changes
the corresponding ordered monomial by the displayed central factor. -/
theorem ordered_shear (i j k : ℤ) :
    z ^ (i - k * j) * (z ^ k * F) ^ j =
      p ^ (k * (j * (j - 1) / 2)) * (z ^ i * F ^ j) := by
  have he := hz.ordered_zpow hf h k 1 j
  rw [zpow_one, one_mul, one_mul] at he
  rw [he, ← mul_assoc, (hz.zpow_zpow _ _).symm.eq, mul_assoc,
    ← mul_assoc (z ^ _), ← zpow_add, sub_add_cancel]

end MonomialFiber
