/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.FiniteType

/-! # Rank from the existence of a finite basis -/

public section

namespace Module

/-- A module admitting a basis indexed by `Fin n` has rank `n`, without a
choice of basis in the statement. -/
theorem finrank_eq_of_nonempty_basis_fin (R M : Type*) [Semiring R] [StrongRankCondition R]
    [AddCommMonoid M] [Module R M] (n : ℕ) [Nonempty (Basis (Fin n) R M)] :
    finrank R M = n := by
  obtain ⟨b⟩ := ‹Nonempty (Basis (Fin n) R M)›
  rw [finrank_eq_card_basis b, Fintype.card_fin]

/-- A finite torsion-free module vanishes when its rank is an exponent killing
a scalar of infinite order. -/
theorem subsingleton_of_pow_finrank_eq_one {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M] [Module.Finite R M]
    {q : R} (hq : ¬ IsOfFinOrder q) (he : q ^ finrank R M = 1) :
    Subsingleton M := by
  rw [← finrank_zero_iff (R := R)]
  exact Nat.eq_zero_of_not_pos fun hp ↦ hq (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, hp, he⟩)

end Module
