/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.FittingIdeal.Projective.Basic
import TauCeti.RingTheory.FittingIdeal.Principal

/-! # Fitting equations for fixed rank without finite presentation -/

public section

open TauCeti Submodule

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- The Fitting ideal in degree `r` being the unit ideal and the lower
ones vanishing characterize projectivity of rank `r`. In rank zero
only the unit ideal test remains. -/
theorem projective_rankAtStalk_iff_fittingIdeal (r : ℕ) :
    (Projective R M ∧ ∀ p : PrimeSpectrum R, rankAtStalk M p = r) ↔
      fittingIdeal R M r = ⊤ ∧ ∀ k < r, fittingIdeal R M k = ⊥ := by
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨fittingIdeal_eq_top_iff_forall_rankAtStalk_le.mpr fun p ↦ (h p).le,
      fun k hk ↦ fittingIdeal_eq_bot_iff_forall_lt_rankAtStalk.mpr fun p ↦ (h p).symm ▸ hk⟩
  rintro ⟨hr, h⟩
  obtain ⟨hp, he⟩ := projective_quotient_torsionBySet_fittingIdeal
    (R := R) (M := M) ⟨1, one_mem _, by rw [hr, Ideal.span_singleton_one]⟩ h
  have ht : torsionBySet R M (fittingIdeal R M r) = ⊥ := by
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    have h1 : (1 : R) ∈ fittingIdeal R M r := by rw [hr]; trivial
    simpa using (mem_torsionBySet_iff _ _).mp hx ⟨1, h1⟩
  let e := quotEquivOfEqBot _ ht
  exact ⟨Projective.of_equiv e, fun p ↦ (congrFun (rankAtStalk_eq_of_equiv e) p).symm.trans (he p)⟩

end Module
