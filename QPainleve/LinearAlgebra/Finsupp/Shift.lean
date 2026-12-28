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
    {F : (ℤ →₀ K) → (ℤ →₀ K)} (hF : ∀ j, ∃ u : Kˣ, F (single j 1) = (u : K) • single (j + 1) 1)
    {P : Submodule K (ℤ →₀ K)}

include hF in
/-- Forward invariance makes the set of occupied eigenlines an upper set. -/
theorem isUpperSet_single_mem_of_shift (hp : MapsTo F P P) :
    IsUpperSet {j | single j 1 ∈ P} := by
  refine isUpperSet_setOfPred.mpr (monotone_int_of_le_succ fun j ↦ ?_)
  intro h
  obtain ⟨u, hu⟩ := hF j
  rw [← P.smul_mem_iff_of_isUnit u.isUnit, ← hu]
  exact hp h

/-- Backward invariance makes the set of occupied eigenlines a lower set. -/
theorem isLowerSet_single_mem_of_shift
    (hF : ∀ j, ∃ c : K, F (single j 1) = c • single (j + 1) 1) (hp : ∀ x, F x ∈ P → x ∈ P) :
    IsLowerSet {j | single j 1 ∈ P} := by
  refine isLowerSet_setOfPred.mpr (antitone_int_of_succ_le fun j ↦ ?_)
  intro h
  obtain ⟨u, hu⟩ := hF j
  apply hp
  rw [hu]
  exact P.smul_mem u h

end

variable {K : Type*} [Field K]
    {X : Module.End K (ℤ →₀ K)} {u : ℤ → K} (hu : Function.Injective u)
    (hX : ∀ j, X (single j 1) = u j • single j 1)
    {F : (ℤ →₀ K) → (ℤ →₀ K)} (hF : ∀ j, ∃ u : Kˣ, F (single j 1) = (u : K) • single (j + 1) 1)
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
    · exact isLowerSet_single_mem_of_shift (F := F) (fun j ↦ by
        obtain ⟨u, hu⟩ := hF j
        exact ⟨u, hu⟩) hb hji hi
  rw [P.eq_supported_of_diagonal hu hX hx, he, supported_univ]

end Submodule
