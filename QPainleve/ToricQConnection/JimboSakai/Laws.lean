/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.JimboSakai.Steps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Scalar equations on the Jimbo–Sakai chart

We normalize the cleared formulas in the four auxiliary parameters.
The denominator hypotheses for the three equations are kept separate.
-/

public section

open Matrix
open scoped Matrix

namespace QPainleve.ToricQConnection.JimboSakai.Parameters

variable {K : Type*} [Field K] (p : Parameters K)

/-- First moving parameter in the second coordinate. -/
def b₁ := p.a₁ * p.a₂ / p.θ₁

/-- Formula for `b₁` in the original parameters. -/
theorem b₁_def : p.b₁ = p.a₁ * p.a₂ / p.θ₁ := by rfl

/-- Second moving parameter in the second coordinate. -/
def b₂ := p.a₁ * p.a₂ / p.θ₂

/-- Formula for `b₂` in the original parameters. -/
theorem b₂_def : p.b₂ = p.a₁ * p.a₂ / p.θ₂ := by rfl

/-- First fixed parameter in the second coordinate. -/
def b₃ := 1 / (p.q * p.κ₁)

/-- Formula for `b₃` in the original parameters. -/
theorem b₃_def : p.b₃ = 1 / (p.q * p.κ₁) := by rfl

/-- Second fixed parameter in the second coordinate. -/
def b₄ := 1 / p.κ₂

/-- Formula for `b₄` in the original parameters. -/
theorem b₄_def : p.b₄ = 1 / p.κ₂ := by rfl

@[simp] theorem shift_b₁ : p.shift.b₁ = p.b₁ := by simp [b₁]

@[simp] theorem shift_b₂ : p.shift.b₂ = p.b₂ := by simp [b₂]

@[simp] theorem shift_b₃ : p.shift.b₃ = p.b₃ := by simp [b₃]

@[simp] theorem shift_b₄ : p.shift.b₄ = p.b₄ := by simp [b₄]

variable {p} {E L : Matrix (Fin 2) (Fin 2) K} {c d : Coordinates K}

/-- The nonzero spectral product forces both leading coefficients and all four roots
to be nonzero. -/
theorem Balanced.factors_ne_zero (hb : p.Balanced) (ht : p.θ₁ * p.θ₂ ≠ 0) :
    ((p.κ₁ ≠ 0 ∧ p.κ₂ ≠ 0) ∧ (p.a₁ ≠ 0 ∧ p.a₂ ≠ 0)) ∧ (p.a₃ ≠ 0 ∧ p.a₄ ≠ 0) := by
  simpa only [← (balanced_iff p).mp hb, mul_ne_zero_iff] using ht

/-- The auxiliary constraint, including the factor of `q` from the last label. -/
theorem Balanced.ratio (hb : p.Balanced) (hq : p.q ≠ 0)
    (ht : p.θ₁ * p.θ₂ ≠ 0) :
    p.b₁ * p.b₂ / (p.b₃ * p.b₄) = p.q * p.a₁ * p.a₂ / (p.a₃ * p.a₄) := by
  obtain ⟨⟨⟨hk₁, hk₂⟩, _⟩, ha₃, ha₄⟩ := hb.factors_ne_zero ht
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp ht
  rw [balanced_iff] at hb
  rw [b₁, b₂, b₃, b₄, one_div, one_div, ← mul_inv,
    div_eq_div_iff (inv_ne_zero (mul_ne_zero (mul_ne_zero hq hk₁) hk₂)) (mul_ne_zero ha₃ ha₄)]
  field_simp
  linear_combination p.a₁ * p.a₂ * hb

variable (h : p.Spectrum E L) (hc : p.Presents (before p.κ₁ p.κ₂ E L) c)
    (hd : p.shift.Presents (after p.q p.κ₁ p.κ₂ E L) d)
    (ht : E 0 1 = L 0 1 * d.Z)

include h hc ht in
/-- The second-coordinate evolution. -/
theorem Spectrum.second_equation (hw : p.κ₂ * c.W ≠ 0) (hq : p.q * p.κ₁ ≠ 0)
    (hy : p.fixed c.Y ≠ 0) :
    c.Z * d.Z / (p.b₃ * p.b₄) = p.moving c.Y / p.fixed c.Y := by
  have he := mul_left_cancel₀ (hc.right_ne_zero ht hw) (h.second_product hc ht)
  have hk := mul_ne_zero hq (mul_ne_zero_iff.mp hw).1
  rw [b₃, b₄, one_div, one_div, ← mul_inv, div_eq_div_iff (inv_ne_zero hk) hy, ← he,
    mul_comm _ (_⁻¹)]
  simp only [← mul_assoc, inv_mul_cancel₀ hk, one_mul]

include hc ht in
/-- The old slope excludes the fourth auxiliary parameter as the new second coordinate. -/
theorem Presents.sub_b₄_ne_zero (hw : p.κ₂ * c.W ≠ 0) : d.Z - p.b₄ ≠ 0 := by
  intro hz
  have hk := (mul_ne_zero_iff.mp hw).1
  apply hw
  rw [hc.slope_before, ht, sub_eq_zero.mp hz, b₄, mul_left_comm, mul_one_div,
    div_self hk, mul_one, sub_self]

include hc hd ht in
/-- The gauge evolves using the new value of the second coordinate. -/
theorem Presents.gauge_equation (hw : p.κ₂ * c.W ≠ 0)
    (hq : p.q * p.κ₁ ≠ 0) :
    d.W / c.W = p.b₄ / p.b₃ * ((d.Z - p.b₃) / (d.Z - p.b₄)) := by
  obtain ⟨hk, hw'⟩ := mul_ne_zero_iff.mp hw
  have he := mul_left_cancel₀ hk (show p.κ₂ * (d.W * (1 - p.κ₂ * d.Z)) =
      p.κ₂ * (c.W * (1 - p.q * p.κ₁ * d.Z)) from by
    simpa only [mul_assoc] using hc.gauge hd ht)
  rw [← mul_div_assoc, div_eq_div_iff hw' (hc.sub_b₄_ne_zero ht hw),
    b₃, b₄, one_div, one_div, div_inv_eq_mul]
  obtain ⟨hq', hk'⟩ := mul_ne_zero_iff.mp hq
  field_simp
  linear_combination -he


include h hc hd ht in
/-- The first-coordinate evolution. The constant spectral constraint accounts
for both moving parameters in the numerator. -/
theorem Spectrum.first_equation (hb : p.Balanced) (hw : p.κ₂ * c.W ≠ 0)
    (hq : p.q ≠ 0) (hθ : p.θ₁ * p.θ₂ ≠ 0) (hz : d.Z - p.b₃ ≠ 0) :
    c.Y * d.Y / (p.a₃ * p.a₄) =
      (d.Z - p.s * p.b₁) * (d.Z - p.s * p.b₂) / ((d.Z - p.b₃) * (d.Z - p.b₄)) := by
  have he := h.root_product hc hd hb ht
  rw [hc.slope_before, hd.slope_after, ht] at he
  obtain ⟨⟨⟨hk₁, hk₂⟩, ha⟩, ha₃, ha₄⟩ := hb.factors_ne_zero hθ
  have hu₁ := mul_ne_zero (mul_ne_zero hk₁ hk₂) (mul_ne_zero_iff.mpr ha)
  rw [balanced_iff] at hb
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hθ
  have h₃ : L 0 1 - p.κ₂ * (L 0 1 * d.Z) = -p.κ₂ * L 0 1 * (d.Z - p.b₄) := by
    rw [b₄]
    field_simp
    ring
  have h₄ : L 0 1 - p.q * p.κ₁ * (L 0 1 * d.Z) =
      -(p.q * p.κ₁) * L 0 1 * (d.Z - p.b₃) := by
    rw [b₃]
    field_simp
    ring
  have ht₁ : p.s * p.a₁ * p.a₂ - d.Z * p.θ₁ = -p.θ₁ * (d.Z - p.s * p.b₁) := by
    rw [b₁]
    field_simp
    ring
  have ht₂ : p.s * p.a₁ * p.a₂ - d.Z * p.θ₂ = -p.θ₂ * (d.Z - p.s * p.b₂) := by
    rw [b₂]
    field_simp
    ring
  rw [h₃, h₄, ht₁, ht₂] at he
  rw [div_eq_div_iff (mul_ne_zero ha₃ ha₄) (mul_ne_zero hz (hc.sub_b₄_ne_zero ht hw))]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hq hu₁) (pow_ne_zero 2 (hc.right_ne_zero ht hw)))
  linear_combination he - p.q * L 0 1 ^ 2 * (d.Z - p.s * p.b₁) * (d.Z - p.s * p.b₂) * hb

end QPainleve.ToricQConnection.JimboSakai.Parameters
