/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Defs

/-! # Presentations by projected pencils -/

public section

namespace LinearMap

variable {B V W : Type*} [CommSemiring B] [AddCommGroup V] [AddCommGroup W]
  [Module B V] [Module B W]

/-- Pulling a projected pencil back through an invertible change in its
source yields the presentation by the inverse operator. -/
theorem projected_pencil_eq (π : V →ₗ[B] W) (e : V ≃ₗ[B] V) (y : B) :
    π - y • (π ∘ₗ e.toLinearMap) =
      (π ∘ₗ (e.symm.toLinearMap - y • LinearMap.id)) ∘ₗ e.toLinearMap := by
  ext x
  simp

end LinearMap
