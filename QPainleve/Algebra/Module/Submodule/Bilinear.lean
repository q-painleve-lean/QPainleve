/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Bilinear

/-! # Bilinear images of spans -/

public section

open Submodule

/-- The bilinear image of a span is the sum of the images under its generators. -/
theorem LinearMap.map₂_span_range_eq_iSup {ι : Sort*} {R M N P : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P] [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N →ₗ[R] P) (b : ι → M) (U : Submodule R N) :
    map₂ f (span R (Set.range b)) U = ⨆ i, U.map (f (b i)) := by
  rw [span_range_eq_iSup, map₂_iSup_left]
  simp only [map₂_span_singleton_eq_map]
