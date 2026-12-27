/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.PowerSeries.Dilation.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Basic

/-! # The normalized scalar gauge for a dilation -/

public noncomputable section

open scoped PowerSeries

namespace PowerSeries

variable {R : Type*} [CommRing R] {q : R} {a b : R⟦X⟧}
  (hq : ∀ n : ℕ, 0 < n → IsUnit (q ^ n - 1)) (ha : constantCoeff a = 1)

/-- The unique solution with constant term one of x(qX) = a(X)x(X).
The dilation parameter need not be invertible. -/
def dilationGauge : R⟦X⟧ˣ :=
  (isUnit_iff_constantCoeff.mpr
    ((existsUnique_rescale_eq_mul hq ha).choose_spec.1.1.symm ▸ isUnit_one)).unit

@[simp] theorem constantCoeff_dilationGauge :
    constantCoeff (dilationGauge hq ha).val = 1 :=
  (existsUnique_rescale_eq_mul hq ha).choose_spec.1.1

@[simp] theorem rescale_dilationGauge :
    rescale q (dilationGauge hq ha).val = a * (dilationGauge hq ha).val :=
  (existsUnique_rescale_eq_mul hq ha).choose_spec.1.2

theorem eq_dilationGauge {x : R⟦X⟧} (hx : constantCoeff x = 1)
    (he : rescale q x = a * x) : x = (dilationGauge hq ha).val :=
  (existsUnique_rescale_eq_mul hq ha).choose_spec.2 x ⟨hx, he⟩

@[simp] theorem dilationGauge_one :
    dilationGauge hq (map_one (constantCoeff (R := R))) = 1 := by
  apply Units.ext
  exact (eq_dilationGauge hq _ (map_one _) (by simp)).symm

/-- Scalar corrections multiply on products. -/
theorem dilationGauge_mul (hb : constantCoeff b = 1) :
    dilationGauge hq (show constantCoeff (a * b) = 1 by simp [ha, hb]) =
      dilationGauge hq ha * dilationGauge hq hb := by
  apply Units.ext
  symm
  apply eq_dilationGauge
  · simp
  · simp [mul_mul_mul_comm]

/-- The normalized correction commutes with arbitrary coefficient changes. -/
theorem map_dilationGauge {S : Type*} [CommRing S] (f : R →+* S) :
    Units.map (map f).toMonoidHom (dilationGauge hq ha) =
      dilationGauge (q := f q) (a := map f a)
        (fun n hn ↦ by simpa using (hq n hn).map f) (by simp [ha]) := by
  apply Units.ext
  apply eq_dilationGauge
  · simp
  · simp [rescale_map]

/-- If the multiplier is trivial to precision d then so is its normalized
gauge. -/
theorem X_pow_dvd_dilationGauge_sub_one {d : ℕ} (h : X ^ d ∣ a - 1) :
    X ^ d ∣ (dilationGauge hq ha).val - 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hu : ∀ n ≥ d, IsUnit (constantCoeff (1 : R⟦X⟧) * q ^ n - constantCoeff a) := by
    intro n hn
    simpa [ha] using hq n (hd.trans_le hn)
  obtain ⟨x, ⟨hx, he⟩, _⟩ := existsUnique_mul_rescale_sub_mul_eq hu 1 0 (by simpa using h)
  have hc : constantCoeff x = 1 := by
    simpa [X_dvd_iff, sub_eq_zero] using (dvd_trans (dvd_pow_self X hd.ne') hx)
  rw [← eq_dilationGauge hq ha hc (by simpa [sub_eq_zero] using he)]
  exact hx

end PowerSeries
