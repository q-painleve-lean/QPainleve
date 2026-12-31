/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Bilinear

/-! # Bilinear images of spanning families -/

public section

namespace Submodule

/-- A spanning family in the left input computes the bilinear image as a sum of maps. -/
theorem map₂_top_eq_iSup_of_span_range_eq_top {ι R M N P : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P] [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N →ₗ[R] P) {b : ι → M} (hb : span R (Set.range b) = ⊤) (U : Submodule R N) :
    map₂ f ⊤ U = ⨆ i, U.map (f (b i)) := by
  rw [← hb, span_range_eq_iSup, map₂_iSup_left]
  simp only [map₂_span_singleton_eq_map]

end Submodule
