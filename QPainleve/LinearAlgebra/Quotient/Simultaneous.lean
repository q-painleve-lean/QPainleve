/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Simultaneous maps to quotients of a module -/

public section

namespace Submodule

variable {R M I : Type*} [Ring R] [AddCommGroup M] [Module R M] (H : I → Submodule R M)

/-- The joint quotient map is injective exactly when the common intersection vanishes. -/
theorem injective_quotients_iff :
    Function.Injective (LinearMap.pi fun i ↦ (H i).mkQ) ↔ (⨅ i, H i) = ⊥ := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_pi]
  simp

end Submodule
