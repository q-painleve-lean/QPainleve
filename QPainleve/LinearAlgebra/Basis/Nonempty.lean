/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # Freeness and rank from the existence of an indexed basis -/

public section

namespace Module

variable (ι : Type*) {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [h : Nonempty (Basis ι R M)]
include h

/-- A module admitting a basis on a given index type is free. -/
theorem Free.of_nonempty_basis : Free R M := Free.of_basis h.some

/-- The cardinality of a finite basis index determines the rank without choosing a basis. -/
theorem finrank_eq_card_of_nonempty_basis [StrongRankCondition R] [Fintype ι] :
    finrank R M = Fintype.card ι :=
  finrank_eq_card_basis h.some

end Module
