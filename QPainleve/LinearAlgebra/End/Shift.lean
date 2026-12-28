/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import TauCeti.Algebra.Module.Equiv.Basic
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
  exact (e.map_range_of_intertwine e (T - c • 1) (U - c • 1) (fun x ↦ by simp [he x])).symm

end LinearEquiv
