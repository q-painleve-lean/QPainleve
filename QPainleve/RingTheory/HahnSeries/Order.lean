/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.HahnSeries.Addition

/-! # Cancellative scalar actions preserve the order of Hahn series -/

public section

namespace HahnSeries

/-- A zero-preserving scalar action with cancellation on coefficients
preserves the initial exponent, including the value at zero. -/
@[simp] theorem orderTop_smul {Γ R V : Type*} [PartialOrder Γ] [Zero V]
    [SMulZeroClass R V] [IsLeftCancelSMul R V] (r : R) (z : HahnSeries Γ V) :
    (r • z).orderTop = z.orderTop := by
  classical
  have hr (x : V) : r • x = 0 ↔ x = 0 :=
    ⟨fun h ↦ IsLeftCancelSMul.left_cancel r x 0 (h.trans (smul_zero r).symm),
      fun h ↦ h.symm ▸ smul_zero r⟩
  have hs : (r • z).support = z.support := by
    ext i
    simp only [mem_support, coeff_smul, ne_eq, hr]
  simp only [orderTop, ← support_eq_empty_iff, hs]

end HahnSeries
