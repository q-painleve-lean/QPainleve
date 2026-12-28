/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Prod

/-! # Disjoint ranges of the components of an injective copairing -/

public section

namespace LinearMap

variable {R A B M : Type*} [Semiring R]
     [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid M] [Module R M] (f : A →ₗ[R] M) (g : B →ₗ[R] M)

/-- Injectivity of a copairing implies that its two images are disjoint. -/
theorem disjoint_range_of_injective_coprod (h : Function.Injective (f.coprod g)) :
    Disjoint (range f) (range g) := by
  rw [Submodule.disjoint_def]
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  have H : (a, (0 : B)) = (0, b) := h (by simp [hb])
  simpa using congrArg (fun p ↦ f p.1) H

end LinearMap
