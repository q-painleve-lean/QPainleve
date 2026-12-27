/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic

/-! # Projecting a generating set onto the kernel of a split linear form -/

public section

open Submodule

namespace LinearMap

/-- Subtracting the component along a section from each generator gives
generators of the kernel. Neither freeness nor finiteness is needed. -/
theorem ker_eq_span_image_sub_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (p : M →ₗ[R] R) {v : M} (hv : p v = 1) {s : Set M} (hs : span R s = ⊤) :
    ker p = span R ((fun x ↦ x - p x • v) '' s) := by
  let f := LinearMap.id - toSpanSingleton R M v ∘ₗ p
  change _ = span R (f '' s)
  rw [span_image, hs, Submodule.map_top]
  ext x
  constructor
  · intro hx
    exact ⟨x, by simp [f, mem_ker.mp hx]⟩
  · rintro ⟨y, rfl⟩
    simp [f, hv]

end LinearMap
