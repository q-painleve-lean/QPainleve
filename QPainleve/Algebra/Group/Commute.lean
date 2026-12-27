/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Semiconj.Basic

/-!
# Integer powers of a commuting pair up to a central factor
-/

public section

/-- Interchanging two integer powers multiplies by the central factor raised
to the product of their exponents. -/
theorem Commute.zpow_mul_zpow_of_mul_eq {G : Type*} [Group G] {c x f : G}
    (hx : Commute c x) (hf : Commute c f) (h : f * x = c * x * f) (i j : ℤ) :
    f ^ i * x ^ j = c ^ (i * j) * x ^ j * f ^ i := by
  have h₀ : SemiconjBy f x (c * x) := h
  have hj := (h₀.zpow_right j).eq
  rw [hx.mul_zpow] at hj
  have h' : SemiconjBy (x ^ j) f ((c ^ j)⁻¹ * f) := by
    rw [SemiconjBy, mul_assoc, hj, ← mul_assoc, inv_mul_cancel_left]
  have hi := (h'.zpow_right i).eq
  rw [(hf.zpow_left j).inv_left.mul_zpow, inv_zpow, mul_assoc] at hi
  rw [Int.mul_comm i j, zpow_mul, mul_assoc, hi, mul_inv_cancel_left]
