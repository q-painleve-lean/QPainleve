/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # Independent units over a countable base -/

public section

open Cardinal

/-- An uncountable field contains a family of algebraically
independent units over a countable subring indexed by any type embedding into the field. -/
theorem exists_algebraicIndependent_units_of_uncountable (R K : Type*) {ι : Type*}
    [CommRing R] [Countable R] [Field K] [Uncountable K] [Algebra R K]
    [FaithfulSMul R K] (e : ι ↪ K) :
    ∃ t : ι → Kˣ, AlgebraicIndependent R fun i ↦ (t i : K) := by
  have : Nontrivial R := RingHom.domain_nontrivial (algebraMap R K)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  have he := hs.lift_cardinalMk_eq_of_aleph0_lt aleph0_lt_mk
  obtain ⟨b⟩ := Cardinal.eq.mp (lift_inj.mp he)
  have hi := hs.1.comp (b.symm ∘ e) (b.symm.injective.comp e.injective)
  exact ⟨fun i ↦ Units.mk0 _ (hi.ne_zero i), hi⟩
