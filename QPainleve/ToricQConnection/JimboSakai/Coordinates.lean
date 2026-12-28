/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.JimboSakai.Rotation
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Jimbo–Sakai coordinates on the factorization chart

All coordinate equations are cleared. In particular neither diagonal
value is used as a denominator. The spectral hypotheses separate the
moving quadratic, the fixed quadratic and the trace at zero.
-/

public section

open Matrix
open scoped Matrix

namespace QPainleve.ToricQConnection.JimboSakai

/-- The spectral parameters at one time. The moving roots are `s a₁` and `s a₂`. -/
@[ext] structure Parameters (R : Type*) where
  /-- Multiplicative time step. -/
  q : R
  /-- Current time. -/
  s : R
  /-- First leading eigenvalue. -/
  κ₁ : R
  /-- Second leading eigenvalue. -/
  κ₂ : R
  /-- First eigenvalue at zero divided by the time parameter. -/
  θ₁ : R
  /-- Second eigenvalue at zero divided by the time parameter. -/
  θ₂ : R
  /-- First moving root divided by the time parameter. -/
  a₁ : R
  /-- Second moving root divided by the time parameter. -/
  a₂ : R
  /-- First fixed root. -/
  a₃ : R
  /-- Second fixed root, including the final label shift. -/
  a₄ : R

/-- The root, second coordinate and gauge parameter in the ordered eigenbasis. -/
@[ext] structure Coordinates (R : Type*) where
  /-- Root of the upper-right entry. -/
  Y : R
  /-- Coordinate determined by the two diagonal values at the root. -/
  Z : R
  /-- Upper-right slope divided by the second leading eigenvalue. -/
  W : R

namespace Parameters

variable {R : Type*} [CommRing R] (p : Parameters R)

/-- Advance the time parameter by multiplication by `q`. -/
def shift : Parameters R := { p with s := p.q * p.s }

/-- The shift changes just the time component. -/
theorem shift_def : p.shift = { p with s := p.q * p.s } := by rfl

@[simp] theorem shift_q : p.shift.q = p.q := by rfl

@[simp] theorem shift_s : p.shift.s = p.q * p.s := by rfl

@[simp] theorem shift_κ₁ : p.shift.κ₁ = p.κ₁ := by rfl

@[simp] theorem shift_κ₂ : p.shift.κ₂ = p.κ₂ := by rfl

@[simp] theorem shift_θ₁ : p.shift.θ₁ = p.θ₁ := by rfl

@[simp] theorem shift_θ₂ : p.shift.θ₂ = p.θ₂ := by rfl

@[simp] theorem shift_a₁ : p.shift.a₁ = p.a₁ := by rfl

@[simp] theorem shift_a₂ : p.shift.a₂ = p.a₂ := by rfl

@[simp] theorem shift_a₃ : p.shift.a₃ = p.a₃ := by rfl

@[simp] theorem shift_a₄ : p.shift.a₄ = p.a₄ := by rfl

/-- The two moving factors of the determinant. -/
def moving (x : R) := (x - p.s * p.a₁) * (x - p.s * p.a₂)

/-- The two fixed factors of the determinant. -/
def fixed (x : R) := (x - p.a₃) * (x - p.a₄)

/-- Expand the two moving factors. -/
theorem moving_def (x : R) : p.moving x = (x - p.s * p.a₁) * (x - p.s * p.a₂) := by rfl

/-- Expand the two fixed factors. -/
theorem fixed_def (x : R) : p.fixed x = (x - p.a₃) * (x - p.a₄) := by rfl

/-- The nonmoving quadratic is unchanged at the next time. -/
@[simp] theorem shift_fixed : p.shift.fixed = p.fixed := by rfl

/-- The constant determinant constraint. -/
def Balanced : Prop :=
  p.κ₁ * p.κ₂ * (p.a₁ * p.a₂) * (p.a₃ * p.a₄) = p.θ₁ * p.θ₂

/-- Expand the spectral constraint in the original parameters. -/
theorem balanced_iff : p.Balanced ↔
    p.κ₁ * p.κ₂ * (p.a₁ * p.a₂) * (p.a₃ * p.a₄) = p.θ₁ * p.θ₂ := by rfl

@[simp] theorem shift_balanced : p.shift.Balanced ↔ p.Balanced := by rfl

/-- The nonzero spectral product forces both leading coefficients and all four roots
to be nonzero. -/
theorem Balanced.factors_ne_zero {p : Parameters R} (hb : p.Balanced) (ht : p.θ₁ * p.θ₂ ≠ 0) :
    ((p.κ₁ ≠ 0 ∧ p.κ₂ ≠ 0) ∧ (p.a₁ ≠ 0 ∧ p.a₂ ≠ 0)) ∧ (p.a₃ ≠ 0 ∧ p.a₄ ≠ 0) := by
  rw [← (balanced_iff p).mp hb] at ht
  obtain ⟨hl, hr⟩ := ne_zero_and_ne_zero_of_mul ht
  obtain ⟨hk, ha⟩ := ne_zero_and_ne_zero_of_mul hl
  exact ⟨⟨ne_zero_and_ne_zero_of_mul hk, ne_zero_and_ne_zero_of_mul ha⟩,
    ne_zero_and_ne_zero_of_mul hr⟩

/-- A cleared description of the coordinate chart for an equation matrix.
At a common root of both quadratics these equations can leave `Z` undetermined. -/
structure Presents (A : R → Matrix (Fin 2) (Fin 2) R) (c : Coordinates R) : Prop where
  upper : ∀ x, A x 0 1 = p.κ₂ * c.W * (x - c.Y)
  first : p.q * c.Z * A c.Y 0 0 = p.moving c.Y
  second : A c.Y 1 1 = p.q * p.κ₁ * p.κ₂ * c.Z * p.fixed c.Y

/-- The equation matrix determines the chart away from common roots of the two quadratics.
The upper-right entry determines the root and slope, and either diagonal equation
then determines the second coordinate. -/
theorem Presents.unique [IsDomain R] {p : Parameters R} {A : R → Matrix (Fin 2) (Fin 2) R}
    {c d : Coordinates R} (hc : p.Presents A c) (hd : p.Presents A d)
    (hw : p.κ₂ * c.W ≠ 0) (hq : p.q * p.κ₁ ≠ 0)
    (hy : p.moving c.Y ≠ 0 ∨ p.fixed c.Y ≠ 0) : c = d := by
  have he := (hc.upper d.Y).symm.trans (hd.upper d.Y)
  rw [sub_self, mul_zero] at he
  have hY := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hw)
  have hs := (hc.upper (c.Y + 1)).symm.trans (hd.upper (c.Y + 1))
  rw [hY, add_sub_cancel_left, mul_one, mul_one] at hs
  obtain ⟨hk, _⟩ := mul_ne_zero_iff.mp hw
  refine Coordinates.ext hY.symm ?_ (mul_left_cancel₀ hk hs)
  rcases hy with hm | hf
  · have h := hd.first
    rw [hY, ← hc.first] at h
    have hu := mul_ne_zero_iff.mp (hc.first.symm ▸ hm : p.q * c.Z * A c.Y 0 0 ≠ 0)
    exact mul_left_cancel₀ (mul_ne_zero_iff.mp hq).1 (mul_right_cancel₀ hu.2 h.symm)
  · have h := hd.second
    rw [hY, hc.second] at h
    exact mul_left_cancel₀ (mul_ne_zero hq hk) (mul_right_cancel₀ hf h)

/-- Spectra of the factors and trace of the old equation at zero. -/
structure Spectrum (E L : Matrix (Fin 2) (Fin 2) R) : Prop where
  trace : E.trace = p.s * (p.a₁ + p.a₂)
  det : E.det = p.s ^ 2 * (p.a₁ * p.a₂)
  fixed_det : ∀ x, (factor p.κ₁ p.κ₂ L x).det = p.κ₁ * p.κ₂ * p.fixed x
  constant_trace : (E * L).trace = -(p.s * (p.θ₁ + p.θ₂))

variable {p} {E L : Matrix (Fin 2) (Fin 2) R}

namespace Spectrum

variable (h : p.Spectrum E L)
include h

/-- The fixed constant term has the prescribed determinant. -/
theorem det_right : L.det = p.κ₁ * p.κ₂ * (p.a₃ * p.a₄) := by
  simpa [factor_def, fixed] using h.fixed_det 0

omit h in
/-- The moving polynomial is recovered from trace and determinant. -/
theorem det_left (ht : E.trace = p.s * (p.a₁ + p.a₂))
    (hd : E.det = p.s ^ 2 * (p.a₁ * p.a₂)) (x : R) : (x • 1 - E).det = p.moving x := by
  have hdet := TauCeti.Matrix.det_smul_sub_smul_one_fin_two E (-1) (-x)
  rw [neg_smul, one_smul, neg_smul, sub_neg_eq_add, neg_add_eq_sub, ht, hd] at hdet
  rw [hdet, moving_def]
  ring

/-- Scaling the first factor moves exactly the two designated roots. -/
theorem det_shift (x : R) : (x • 1 - p.q • E).det = p.shift.moving x := by
  apply det_left (p := p.shift)
  · rw [Matrix.trace_smul, h.trace, smul_eq_mul, shift_s, shift_a₁, shift_a₂, mul_assoc]
  · rw [Matrix.det_smul, h.det, Fintype.card_fin, shift_s, shift_a₁, shift_a₂, mul_pow, mul_assoc]

/-- The old determinant on the entire affine line. -/
@[simp] theorem det_before (x : R) :
    (before p.κ₁ p.κ₂ E L x).det = p.κ₁ * p.κ₂ * p.moving x * p.fixed x := by
  rw [before_def, Matrix.det_mul, det_left h.trace h.det, h.fixed_det]
  ring

/-- The new determinant on the entire affine line. -/
@[simp] theorem det_after (x : R) :
    (after p.q p.κ₁ p.κ₂ E L x).det = p.κ₁ * p.κ₂ * p.shift.moving x * p.fixed x := by
  rw [after_def, Matrix.det_mul, h.det_shift, h.fixed_det]
  ring

end Spectrum

end Parameters

end QPainleve.ToricQConnection.JimboSakai
