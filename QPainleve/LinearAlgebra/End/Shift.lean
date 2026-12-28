/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Equiv

/-! # Shifted images under surjective intertwiners -/

public section

open LinearMap

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {T : Module.End R M} {U : Module.End R N}
    (e : M →ₗ[R] N) (hs : Function.Surjective e)
    (he : Function.Semiconj e T U)

include hs he in
/-- A surjective intertwiner maps each shifted image onto the corresponding shifted image. -/
theorem range_shift_of_semiconj (c : R) :
    range (U - c • 1) = (range (T - c • 1)).map e := by
  have hc : e ∘ₗ (T - c • 1) = (U - c • 1) ∘ₗ e := by
    ext x
    simp [he x]
  rw [← range_comp, hc, range_comp_of_range_eq_top _ (range_eq_top.mpr hs)]

end LinearMap
