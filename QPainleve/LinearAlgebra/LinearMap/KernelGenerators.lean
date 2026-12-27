/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic

/-! # Projecting a generating set onto the kernel of a split linear map -/

public section

open Submodule

namespace LinearMap

/-- Subtracting the component along a section from each generator gives
generators of the kernel. Neither freeness nor finiteness is needed. -/
theorem ker_eq_span_image_of_comp_eq_id {R M P : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (p : M →ₗ[R] P) (g : P →ₗ[R] M) (hg : p ∘ₗ g = .id) {s : Set M} (hs : span R s = ⊤) :
    ker p = span R (((LinearMap.id : M →ₗ[R] M) - g ∘ₗ p) '' s) := by
  rw [span_image, hs, Submodule.map_top]
  exact LinearMap.ker_eq_range_of_comp_eq_id hg

end LinearMap
