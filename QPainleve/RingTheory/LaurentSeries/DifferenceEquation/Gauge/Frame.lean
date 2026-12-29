/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Gauge.Basic

/-! # The multiplicative error of a change of frame -/

public section

open scoped LaurentSeries
open Matrix

namespace TauCeti.LaurentSeries

variable {R n l : Type*} [CommRing R] [Fintype n] [Fintype l] [DecidableEq l]
    (q : Rˣ) (A : Matrix n n R⸨X⸩) (D : Matrix l l R⸨X⸩)
    {G : Matrix n l R⸨X⸩} {H : Matrix l n R⸨X⸩}

/-- Compute the gauge equation relative to an approximate frame and
a chosen inverse for the model. The correction need not be invertible. -/
theorem mul_gaugeDifference_mul_of_frame (hh : H * G = 1)
    {L : Matrix l l R⸨X⸩} (hl : L * D = 1) (X Y : Matrix l l R⸨X⸩) :
    H * gaugeDifference q A (Y * D) (G * X) =
      gaugeDifference q ((1 + (H * A * G.map (rescale q) * L - 1)) * D) (Y * D) X := by
  rw [gaugeDifference_apply, gaugeDifference_apply, Matrix.map_mul, Matrix.mul_sub,
    ← Matrix.mul_assoc H (G * X), ← Matrix.mul_assoc H G, hh, Matrix.one_mul,
    add_sub_cancel, Matrix.mul_assoc _ L D, hl, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- A correction solves the original gauge equation exactly if and only if
it solves the equation with the multiplicative error in the new frame. -/
theorem gaugeDifference_mul_eq_zero_iff_of_frame [DecidableEq n]
    (hh : H * G = 1) (hg : G * H = 1)
    {L : Matrix l l R⸨X⸩} (hl : L * D = 1) (X Y : Matrix l l R⸨X⸩) :
    gaugeDifference q A (Y * D) (G * X) = 0 ↔
      gaugeDifference q ((1 + (H * A * G.map (rescale q) * L - 1)) * D) (Y * D) X = 0 := by
  rw [← mul_gaugeDifference_mul_of_frame q A D hh hl]
  refine ⟨fun h ↦ by rw [h, Matrix.mul_zero], fun h ↦ ?_⟩
  have he := congrArg (G * ·) h
  rwa [← Matrix.mul_assoc, hg, Matrix.one_mul, Matrix.mul_zero] at he

/-- A gauge from a system with error term to a system with residual
error is equivalently a factorization after twisted conjugation. -/
theorem gaugeDifference_eq_zero_iff_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n R⸨X⸩} (hM : IsUnit M) (e v w : Matrix n n R⸨X⸩) :
    gaugeDifference q ((1 + e) * M) ((1 + w) * M) (1 + v) = 0 ↔
      (1 + v) * (1 + w) = (1 + e) * (1 + M * v.map (rescale q) * M⁻¹) := by
  rw [gaugeDifference_apply, sub_eq_zero, eq_comm, ← hM.mul_left_inj
    (b := (1 + v) * (1 + w)), Matrix.map_add _ (map_add _),
    Matrix.map_one _ (map_zero _) (map_one _), mul_assoc, mul_assoc (1 + v),
    mul_assoc (1 + e) (1 + _), add_mul 1 (_ * M⁻¹) M, one_mul, mul_assoc _ M⁻¹,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM), mul_one,
    mul_add M, mul_one]

end TauCeti.LaurentSeries
