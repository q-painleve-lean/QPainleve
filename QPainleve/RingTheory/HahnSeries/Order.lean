/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.HahnSeries.Addition

/-! # Unit scalars preserve the order of Hahn series -/

public section

namespace HahnSeries

/-- Multiplication by a scalar unit preserves the initial exponent,
including the value at zero. -/
@[simp] theorem orderTop_units_smul {Γ R V : Type*} [LinearOrder Γ] [Monoid R]
    [AddMonoid V] [DistribMulAction R V] (u : Rˣ) (z : HahnSeries Γ V) :
    (u • z).orderTop = z.orderTop := by
  rw [Units.smul_def]
  refine le_antisymm ?_ (orderTop_le_orderTop_smul _ _)
  simpa [← mul_smul] using orderTop_le_orderTop_smul (↑u⁻¹ : R) ((u : R) • z)

end HahnSeries
