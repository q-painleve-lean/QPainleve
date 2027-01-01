/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic

/-! # Generating sets and images under scalar actions -/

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

open scoped Pointwise

/-- An intertwining function carries a scaled set to an image whose span
is the corresponding translate. No additive structure on the source is needed. -/
theorem Function.Semiconj.span_image_smul {M N A B : Type*} [SMul A M] [Monoid B]
    [AddCommMonoid N] [DistribMulAction B N] {f : M → N} {u : A} {v : B}
    (h : Function.Semiconj f (u • ·) (v • ·)) (S : Type*) [Semiring S] [Module S N]
    [SMulCommClass B S N] (s : Set M) :
    Submodule.span S (f '' (u • s)) = v • Submodule.span S (f '' s) := by
  rw [← Set.image_smul, Set.image_comm h, Set.image_smul, Submodule.span_smul]
