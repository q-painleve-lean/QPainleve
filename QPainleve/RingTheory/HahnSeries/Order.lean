/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.HahnSeries.Addition
import TauCeti.RingTheory.HahnSeries.Map

/-! # Cancellative scalar actions preserve the order of Hahn series -/

public section

namespace HahnSeries

/-- A zero-preserving scalar action with cancellation on coefficients
preserves the initial exponent, including the value at zero. -/
@[simp] theorem orderTop_smul {Γ R V : Type*} [PartialOrder Γ] [Zero V]
    [SMulZeroClass R V] [IsLeftCancelSMul R V] (r : R) (z : HahnSeries Γ V) :
    (r • z).orderTop = z.orderTop :=
  orderTop_map_of_injective z (g := SMulZeroClass.toZeroHom V r)
    (fun x y h ↦ IsLeftCancelSMul.left_cancel r x y h)

end HahnSeries
