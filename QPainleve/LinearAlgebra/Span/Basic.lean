/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic

/-! # Nonzero elements of a generating set -/

public section

namespace Submodule

/-- A spanning set for a nontrivial module contains a nonzero vector. -/
theorem nonempty_sdiff_zero_of_span_eq_top {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Nontrivial M] {s : Set M} (h : span R s = ⊤) :
    (s \ {0}).Nonempty := by
  by_contra! he
  rw [← span_sdiff_singleton_zero (s := s), he, span_empty] at h
  exact bot_ne_top h

end Submodule
