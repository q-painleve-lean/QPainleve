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
including the value at zero. Cancellation on coefficients is automatic for
a monoid action. Stating it separately avoids competing scalar actions on V. -/
@[simp] theorem orderTop_units_smul {Γ R V : Type*} [PartialOrder Γ] [Monoid R]
    [Zero V] [SMulZeroClass R V] [IsLeftCancelSMul Rˣ V] (u : Rˣ) (z : HahnSeries Γ V) :
    (u • z).orderTop = z.orderTop := by
  classical
  have hu (x : V) : u • x = 0 ↔ x = 0 :=
    ⟨fun h ↦ IsLeftCancelSMul.left_cancel u x 0 (h.trans (smul_zero u).symm),
      fun h ↦ h.symm ▸ smul_zero u⟩
  have hs : (u • z).support = z.support := by
    ext i
    simp only [mem_support, coeff_smul, ne_eq, hu]
  simp only [orderTop, ← support_eq_empty_iff, hs]

end HahnSeries
