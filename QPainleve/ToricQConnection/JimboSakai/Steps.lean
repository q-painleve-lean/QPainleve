/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.JimboSakai.Coordinates
import Mathlib.Tactic.LinearCombination

/-!
# Recovering the time coordinate without division

The new coordinate is read off from either diagonal entry at the new
upper-right root. Once recovered, it determines the product of successive
second coordinates and the gauge ratio by cleared equations.
-/

public section

open Matrix
open scoped Matrix

namespace QPainleve.ToricQConnection.JimboSakai.Parameters

variable {R : Type*} [CommRing R] {p : Parameters R}
    {E L : Matrix (Fin 2) (Fin 2) R} {c d : Coordinates R}
    (h : p.Spectrum E L) (hc : p.Presents (before p.κ₁ p.κ₂ E L) c)
    (hd : p.shift.Presents (after p.q p.κ₁ p.κ₂ E L) d)

include hc in
/-- The old slope expressed in terms of the two off-diagonal entries. -/
theorem Presents.slope_before :
    p.κ₂ * c.W = L 0 1 - p.κ₂ * E 0 1 := by
  have h₀ := hc.upper 0
  have h₁ := hc.upper 1
  rw [before_apply_zero_one] at h₀ h₁
  linear_combination h₀ - h₁

include hd in
/-- The new slope expressed in terms of the same entries. -/
theorem Presents.slope_after :
    p.κ₂ * d.W = L 0 1 - p.q * p.κ₁ * E 0 1 := by
  have h₀ := hd.upper 0
  have h₁ := hd.upper 1
  rw [after_apply_zero_one, shift_κ₂] at h₀ h₁
  linear_combination h₀ - h₁

include h hd in
/-- The new coordinate satisfies the same linear equation in both diagonal charts.
This only requires one of the moving and fixed terms to be cancellable. -/
theorem Spectrum.time_coordinate
    (hy : IsRightRegular (p.shift.moving d.Y) ∨
      IsRightRegular (p.q * (p.κ₁ * p.κ₂ * p.fixed d.Y))) :
    E 0 1 = L 0 1 * d.Z := by
  have hz := hd.upper d.Y
  rw [sub_self, mul_zero] at hz
  obtain ⟨h₁, h₂⟩ := after_diagonal _ _ _ _ _ _ hz
  rw [h.det_shift] at h₁
  rw [h.fixed_det] at h₂
  rcases hy with hy | hy
  · have hf := hd.first
    rw [shift_q] at hf
    apply hy
    linear_combination d.Z * h₁ - E 0 1 * hf
  · have hs := hd.second
    rw [shift_q, shift_κ₁, shift_κ₂, shift_fixed] at hs
    apply hy
    linear_combination -h₂ + L 0 1 * hs

include h hc in
/-- The second equation of the system, before cancelling the shared slope factor. -/
theorem Spectrum.second_product (ht : E 0 1 = L 0 1 * d.Z) :
    L 0 1 * (p.q * p.κ₁ * p.κ₂ * c.Z * d.Z * p.fixed c.Y) = L 0 1 * p.moving c.Y := by
  have hz := hc.upper c.Y
  rw [sub_self, mul_zero] at hz
  have he := (before_diagonal _ _ _ _ _ hz).2
  rw [ht, hc.second, det_left h.trace h.det] at he
  convert he using 1
  ring

include hc hd in
/-- Cleared gauge law, with the shifted second coordinate. -/
theorem Presents.gauge (ht : E 0 1 = L 0 1 * d.Z) :
    p.κ₂ * d.W * (1 - p.κ₂ * d.Z) = p.κ₂ * c.W * (1 - p.q * p.κ₁ * d.Z) := by
  rw [hc.slope_before, hd.slope_after, ht]
  ring

include hc in
/-- A nonzero old slope excludes a vanishing shared off-diagonal entry. -/
theorem Presents.right_ne_zero (ht : E 0 1 = L 0 1 * d.Z) (hw : p.κ₂ * c.W ≠ 0) :
    L 0 1 ≠ 0 := by
  intro hl
  apply hw
  rw [hc.slope_before, ht, hl, zero_mul, mul_zero, sub_zero]


include h hc hd in
/-- The product of successive roots, before cancelling the shared entry of
the fixed factor. This calculation uses the constant spectral constraint. -/
theorem Spectrum.root_product (hb : p.Balanced) (ht : E 0 1 = L 0 1 * d.Z) :
    p.a₁ * p.a₂ * (p.κ₂ * c.W) * (p.κ₂ * d.W) * (c.Y * d.Y) =
      p.q * L 0 1 ^ 2 * (p.s * p.a₁ * p.a₂ - d.Z * p.θ₁) *
        (p.s * p.a₁ * p.a₂ - d.Z * p.θ₂) := by
  have he := before_mul_after_zero p.q p.κ₁ p.κ₂ E L
  rw [hc.upper, hd.upper, shift_κ₂, h.det, h.det_right, h.constant_trace, ht] at he
  rw [balanced_iff] at hb
  linear_combination p.a₁ * p.a₂ * he + p.q * (L 0 1 * d.Z) ^ 2 * hb

end QPainleve.ToricQConnection.JimboSakai.Parameters
