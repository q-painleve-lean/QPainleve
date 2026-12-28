/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.Algebra.Module.Submodule.Equiv

/-! # Shifted images under intertwining equivalences -/

public section

open LinearMap

namespace LinearEquiv

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {T : Module.End R M} {U : Module.End R N} (e : M ≃ₗ[R] N)
    (he : Function.Semiconj e T U)

include he in
/-- Conjugate endomorphisms have corresponding images after any common scalar shift. -/
theorem range_shift_of_semiconj (c : R) :
    range (U - c • 1) = (range (T - c • 1)).map e.toLinearMap := by
  have hc : e.toLinearMap ∘ₗ (T - c • 1) = (U - c • 1) ∘ₗ e.toLinearMap :=
    LinearMap.ext fun x ↦ by simp [he x]
  rw [← LinearMap.range_comp, hc, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

end LinearEquiv
