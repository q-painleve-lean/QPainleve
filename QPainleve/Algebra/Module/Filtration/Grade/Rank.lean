/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Grade.Splitting
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.Data.Int.Interval

/-! # Stalk ranks of finite filtration intervals -/

public section

namespace Submodule

open Module

variable {R A M : Type*} [CommRing R] [Ring A] [SMul R A] [AddCommGroup M]
    [Module R M] [Module A M] [IsScalarTower R A M]
    {F : ℤ → Submodule A M} {l r : ℤ}
    (ha : ∀ i, l ≤ i → i < r → F (i + 1) ≤ F i)
    (hf : ∀ i ∈ Set.Ico l r, Module.Finite R ((F i).Subquotient (F (i + 1))))
    (hp : ∀ i ∈ Set.Ico l r, Projective R ((F i).Subquotient (F (i + 1))))

include ha hf hp

/-- Each grade contributes its own rank at the chosen prime. -/
theorem rankAtStalk_filtrationInterval_eq_sum (h : l ≤ r) (p : PrimeSpectrum R) :
    rankAtStalk ((F l).Subquotient (F r)) p =
      ∑ i : Set.Ico l r, rankAtStalk ((F i).Subquotient (F (i + 1))) p := by
  obtain ⟨e⟩ := nonempty_filtrationIntervalEquiv_pi ha
    (fun i hi hi' ↦ hp i ⟨hi, by omega⟩) h
  have hfi (i : Set.Ico l r) := hf i i.property
  have hpi (i : Set.Ico l r) := hp i i.property
  rw [rankAtStalk_eq_of_equiv e, rankAtStalk_pi, finsum_eq_sum_of_fintype]

/-- At a prime where all grades have the same rank, the interval has
rank equal to the width times the rank of one grade. -/
theorem rankAtStalk_filtrationInterval (h : l ≤ r) (p : PrimeSpectrum R)
    (d : ℕ) (hd : ∀ i ∈ Set.Ico l r, rankAtStalk ((F i).Subquotient (F (i + 1))) p = d) :
    rankAtStalk ((F l).Subquotient (F r)) p = (r - l).toNat * d := by
  rw [rankAtStalk_filtrationInterval_eq_sum ha hf hp h]
  simp [fun i : Set.Ico l r ↦ hd i i.property]

end Submodule
