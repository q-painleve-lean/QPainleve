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

variable {R n l k : Type*} [CommRing R] [Fintype n] [Fintype l] [Fintype k] [DecidableEq l]
    (q : Rˣ) (A : Matrix n n R⸨X⸩)
    {G : Matrix n l R⸨X⸩} {H : Matrix l n R⸨X⸩}

/-- A left inverse transports the gauge difference to the new frame
without changing the target system. -/
theorem mul_gaugeDifference_mul_of_frame (hh : H * G = 1)
    (B : Matrix k k R⸨X⸩) (X : Matrix l k R⸨X⸩) :
    H * gaugeDifference q A B (G * X) =
      gaugeDifference q (H * A * G.map (rescale q)) B X := by
  rw [gaugeDifference_apply, gaugeDifference_apply, Matrix.map_mul, Matrix.mul_sub,
    ← Matrix.mul_assoc H (G * X), ← Matrix.mul_assoc H G, hh, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

/-- A two-sided change of frame preserves the rectangular gauge equation. -/
theorem gaugeDifference_mul_eq_zero_iff_of_frame [DecidableEq n]
    (hh : H * G = 1) (hg : G * H = 1) (B : Matrix k k R⸨X⸩) (X : Matrix l k R⸨X⸩) :
    gaugeDifference q A B (G * X) = 0 ↔
      gaugeDifference q (H * A * G.map (rescale q)) B X = 0 := by
  rw [← mul_gaugeDifference_mul_of_frame q A hh]
  simpa only [Matrix.mul_zero] using
    ((Matrix.mul_right_injective_of_inv G H hg).eq_iff
      (a := gaugeDifference q A B (G * X)) (b := 0)).symm

/-- Write the transformed source as a multiplicative error times a model
with a chosen left inverse. -/
theorem gaugeDifference_mul_eq_zero_iff_of_frame_of_mul_eq_one [DecidableEq n]
    (D : Matrix l l R⸨X⸩) (hh : H * G = 1) (hg : G * H = 1)
    {L : Matrix l l R⸨X⸩} (hl : L * D = 1) (B : Matrix k k R⸨X⸩) (X : Matrix l k R⸨X⸩) :
    gaugeDifference q A B (G * X) = 0 ↔
      gaugeDifference q ((1 + (H * A * G.map (rescale q) * L - 1)) * D) B X = 0 := by
  rw [add_sub_cancel, Matrix.mul_assoc _ L D, hl, Matrix.mul_one]
  exact gaugeDifference_mul_eq_zero_iff_of_frame q A hh hg B X

/-- A gauge between two left multiples of an invertible model gives
an equivalent factorization after twisted conjugation. -/
theorem gaugeDifference_eq_zero_iff_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n R⸨X⸩} (hM : IsUnit M) (E W X : Matrix n n R⸨X⸩) :
    gaugeDifference q (E * M) (W * M) X = 0 ↔ X * W = E * (M * X.map (rescale q) * M⁻¹) := by
  rw [gaugeDifference_apply, sub_eq_zero, eq_comm, ← hM.mul_left_inj (b := X * W),
    mul_assoc X, mul_assoc E, mul_assoc E (_ * M⁻¹), mul_assoc _ M⁻¹,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM), mul_one]

/-- Specialize twisted conjugation to a correction of the identity gauge. -/
theorem gaugeDifference_one_add_eq_zero_iff_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n R⸨X⸩} (hM : IsUnit M) (E W v : Matrix n n R⸨X⸩) :
    gaugeDifference q (E * M) (W * M) (1 + v) = 0 ↔
      (1 + v) * W = E * (1 + M * v.map (rescale q) * M⁻¹) := by
  rw [gaugeDifference_eq_zero_iff_of_isUnit q hM, Matrix.map_add _ (map_add _),
    Matrix.map_one _ (map_zero _) (map_one _), mul_add, mul_one, add_mul M _ M⁻¹,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM)]

end TauCeti.LaurentSeries
