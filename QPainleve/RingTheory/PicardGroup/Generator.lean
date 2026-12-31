/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
import QPainleve.LinearAlgebra.Span.Generator

/-! # Choosing a generator of an invertible module -/

public section

open Function LinearMap Submodule

namespace Module.Invertible

variable {R L : Type*} [CommSemiring R] [AddCommMonoid L] [Module R L] [Module.Invertible R L]

/-- A line is free exactly when it admits a global generator. -/
theorem free_iff_exists_span_singleton_eq_top :
    Free R L ↔ ∃ x : L, span R {x} = ⊤ := by
  rw [free_iff_linearEquiv]
  constructor
  · rintro ⟨e⟩
    exact ⟨e.symm 1, e.span_singleton_eq_top_iff_isUnit.mpr (by simp)⟩
  · rintro ⟨x, hx⟩
    exact ⟨(LinearEquiv.ofBijective _ (bijective_toSpanSingleton_iff.mpr hx)).symm⟩

end Module.Invertible
