/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Rescale
public import Mathlib.Data.ZMod.Basic

/-! # Vanishing for distinct dilation orbits -/

public section

open HahnSeries
open scoped LaurentSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommSemiring R] {m : ℕ} [NeZero m] (p : Rˣ)

/-- Two distinct residues give distinct dilation orbits. This uses only
multiplicative cancellation and infinite order of the dilation. -/
theorem eq_zero_of_rescale_residue [IsCancelMulZero R]
    (hp : Function.Injective fun k : ℤ ↦ p ^ k) {i j : ZMod m}
    (hij : i ≠ j) (x : R⸨X⸩)
    (hx : rescale (p ^ m) x = (↑(p ^ ((j.val : ℤ) - i.val)) : R) • x) : x = 0 := by
  ext k
  apply coeff_eq_zero_of_rescale_eq_smul hx
  intro he
  have he' := Units.ext he
  rw [← zpow_natCast, ← zpow_mul] at he'
  have hz : (m : ℤ) * k = (j.val : ℤ) - i.val := hp he'
  have := congrArg (fun t : ℤ ↦ (t : ZMod m)) hz
  simp at this
  exact hij (sub_eq_zero.mp this.symm).symm

end TauCeti.LaurentSeries
