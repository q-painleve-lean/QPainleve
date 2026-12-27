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
@[simp] theorem orderTop_units_smul {Γ R V : Type*} [PartialOrder Γ] [Monoid R]
    [AddMonoid V] [DistribMulAction R V] (u : Rˣ) (z : HahnSeries Γ V) :
    (u • z).orderTop = z.orderTop := by
  classical
  rw [Units.smul_def]
  have hs : ((u : R) • z).support = z.support := by
    ext i
    simp only [mem_support, coeff_smul, ne_eq, u.isUnit.smul_eq_zero]
  simp only [orderTop, hs, u.isUnit.smul_eq_zero]

end HahnSeries
