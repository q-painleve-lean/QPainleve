/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Finsupp.Diagonal
public import Mathlib.Order.UpperLower.Basic

/-! # Invariant subspaces on an infinite orbit of distinct eigenvalues -/

public section

open Module Finsupp Set

namespace Submodule

section

variable {K : Type*} [Semiring K]
    {F : (ℤ →₀ K) → (ℤ →₀ K)} (hF : ∀ j, F (single j 1) = single (j + 1) 1)
    {P : Submodule K (ℤ →₀ K)}

include hF in
/-- Forward invariance makes the set of occupied eigenlines an upper set. -/
theorem isUpperSet_single_mem_of_shift (hp : MapsTo F P P) :
    IsUpperSet {j | single j 1 ∈ P} := by
  intro i j hij hi
  induction j, hij using Int.leInduction with
  | base => exact hi
  | succ j _ ih =>
    change single (j + 1) 1 ∈ P
    rw [← hF]
    exact hp ih

include hF in
/-- Backward invariance makes the set of occupied eigenlines a lower set. -/
theorem isLowerSet_single_mem_of_shift (hp : ∀ x, F x ∈ P → x ∈ P) :
    IsLowerSet {j | single j 1 ∈ P} := by
  intro i j hji hi
  induction j, hji using Int.leInductionDown with
  | base => exact hi
  | pred j _ ih =>
    apply hp
    rw [hF, sub_add_cancel]
    exact ih

end

variable {K : Type*} [Field K]
    {X : Module.End K (ℤ →₀ K)} {u : ℤ → K} (hu : Function.Injective u)
    (hX : ∀ j, X (single j 1) = u j • single j 1)
    {F : (ℤ →₀ K) → (ℤ →₀ K)} (hF : ∀ j, F (single j 1) = single (j + 1) 1)
    {P : Submodule K (ℤ →₀ K)}

include hu hX hF in
/-- The diagonal operator and the two directions of the shift have
no common nonzero proper invariant subspace. -/
theorem eq_top_of_diagonal_shift (hx : MapsTo X P P) (hne : P ≠ ⊥)
    (hf : MapsTo F P P) (hb : ∀ x, F x ∈ P → x ∈ P) : P = ⊤ := by
  obtain ⟨i, hi⟩ := exists_single_mem_of_diagonal hu hX hx hne
  have he : {j | single j 1 ∈ P} = univ := by
    refine eq_univ_of_forall fun j ↦ ?_
    rcases le_total i j with hij | hji
    · exact isUpperSet_single_mem_of_shift hF hf hij hi
    · exact isLowerSet_single_mem_of_shift hF hb hji hi
  rw [P.eq_supported_of_diagonal hu hX hx, he, supported_univ]

end Submodule
