/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Rescale
public import TauCeti.RingTheory.PowerSeries.Coinvariants
import TauCeti.RingTheory.AdicCompletion.CompleteFiltration

/-! # Inverting a scalar difference operator on power series -/

public section

open scoped PowerSeries
open TauCeti

namespace PowerSeries

variable {R : Type*} [CommRing R] {q : R} {a : R⟦X⟧}

/-- The diagonal of a first-order scalar difference operator on degree n. -/
theorem X_pow_dvd_mul_rescale_sub_mul_sub_smul {x : R⟦X⟧} {n : ℕ} (hx : X ^ n ∣ x)
    (q : R) (a b : R⟦X⟧) :
    X ^ (n + 1) ∣ a * rescale q x - b * x - (constantCoeff a * q ^ n - constantCoeff b) • x := by
  obtain ⟨y, rfl⟩ := hx
  rw [map_mul, map_pow, rescale_X, mul_pow, Algebra.smul_def, algebraMap_eq,
    show a * (C q ^ n * X ^ n * rescale q y) - b * (X ^ n * y) -
      C (constantCoeff a * q ^ n - constantCoeff b) * (X ^ n * y) =
      X ^ n * (a * C q ^ n * rescale q y - b * y -
        C (constantCoeff a * q ^ n - constantCoeff b) * y) by ring, pow_succ]
  apply mul_dvd_mul_left
  rw [X_dvd_iff]
  simp [sub_mul, constantCoeff_rescale, mul_assoc]

/-- If all diagonal entries from degree d on are units, then the
difference operator restricts to a bijection on series divisible by Xᵈ. -/
theorem bijOn_mul_rescale_sub_mul {b : R⟦X⟧} {d : ℕ}
    (hu : ∀ n ≥ d, IsUnit (constantCoeff a * q ^ n - constantCoeff b)) :
    Set.BijOn (fun x ↦ a * rescale q x - b * x)
      {x | X ^ d ∣ x} {x | X ^ d ∣ x} := by
  let I : Ideal R⟦X⟧ := Ideal.span {X}
  have hF := ((isCompleteFiltration_pow_smul_top (M := R⟦X⟧) I).comp_add_right d).restrictScalars R
  let B := (LinearMap.mulLeft R a).comp (rescaleAlgHom q).toLinearMap - LinearMap.mulLeft R b
  have he (x : R⟦X⟧) : B x = a * rescale q x - b * x := by
    exact congrArg (fun y ↦ a * y - b * x) (RingHom.congr_fun (coe_rescaleAlgHom q) x)
  have hm (n : ℕ) :
      ((I ^ n • (⊤ : Submodule R⟦X⟧ R⟦X⟧)).restrictScalars R : Set R⟦X⟧) =
        {x | X ^ n ∣ x} := by
    change ((I ^ n * ⊤ : Ideal R⟦X⟧) : Set R⟦X⟧) = _
    unfold I
    rw [Ideal.mul_top, Ideal.span_singleton_pow]
    exact Set.ext fun _ ↦ Ideal.mem_span_singleton
  have hi := hF.bijOn_of_unit_scalar B (fun n ↦ (hu (n + d) (Nat.le_add_left _ _)).unit)
  simp only [hm, he, IsUnit.unit_spec, zero_add] at hi
  rw [← show ⇑B = _ from funext he]
  refine hi ?_
  intro n x hx
  rw [← SetLike.mem_coe, hm] at hx ⊢
  rw [Nat.add_right_comm]
  exact X_pow_dvd_mul_rescale_sub_mul_sub_smul hx q a b

/-- Lift an approximate solution at any precision d. The coefficients
below d can be resonant. -/
theorem existsUnique_mul_rescale_sub_mul_eq {b : R⟦X⟧} {d : ℕ}
    (hu : ∀ n ≥ d, IsUnit (constantCoeff a * q ^ n - constantCoeff b))
    (x₀ c : R⟦X⟧) (h : X ^ d ∣ c - (a * rescale q x₀ - b * x₀)) :
    ∃! x, X ^ d ∣ x - x₀ ∧ a * rescale q x - b * x = c := by
  have hb := bijOn_mul_rescale_sub_mul hu
  obtain ⟨y, hy, he⟩ := hb.surjOn h
  change a * rescale q y - b * y = _ at he
  refine ⟨y + x₀, ⟨by rwa [add_sub_cancel_right], ?_⟩, ?_⟩
  · rw [map_add, mul_add, mul_add, add_sub_add_comm, he, sub_add_cancel]
  · rintro x ⟨hx, hx'⟩
    apply sub_eq_iff_eq_add.mp
    apply hb.injOn hx hy
    change a * rescale q (x - x₀) - b * (x - x₀) = _
    rw [map_sub, mul_sub, mul_sub, sub_sub_sub_comm, hx', ← he]

/-- Every series with constant coefficient one is a multiplicative
dilation coboundary if qⁿ − 1 is a unit for every positive n. -/
theorem existsUnique_rescale_eq_mul
    (hq : ∀ n : ℕ, 0 < n → IsUnit (q ^ n - 1)) (ha : constantCoeff a = 1) :
    ∃! x : R⟦X⟧, constantCoeff x = 1 ∧ rescale q x = a * x := by
  have hu : ∀ n ≥ 1, IsUnit (constantCoeff (1 : R⟦X⟧) * q ^ n - constantCoeff a) := by
    simpa [ha] using! hq
  simpa [X_dvd_iff, sub_eq_zero] using
    existsUnique_mul_rescale_sub_mul_eq hu 1 0 (by simp [X_dvd_iff, ha])

end PowerSeries
