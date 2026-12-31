/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Support
import TauCeti.RingTheory.Finiteness.Nakayama.Basic

/-! # Faithful flatness and the support of a finite module -/

public section

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every localization of a faithfully flat module is nonzero. -/
theorem support_eq_univ_of_faithfullyFlat [FaithfullyFlat R M] :
    support R M = Set.univ := by
  refine Set.eq_univ_of_forall fun p ↦ mem_support_iff.mpr ?_
  exact (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl M).toEquiv.nontrivial

variable [Module.Finite R M] [Flat R M]

/-- A finite flat module is faithfully flat exactly when its support
is the whole spectrum, even if the ring is nonreduced. -/
theorem FaithfullyFlat.iff_support_eq_univ :
    FaithfullyFlat R M ↔ support R M = Set.univ := by
  refine ⟨fun _ ↦ support_eq_univ_of_faithfullyFlat, fun h ↦ ?_⟩
  refine (FaithfullyFlat.iff_flat_and_ideal_smul_eq_top R M).mpr ⟨inferInstance, ?_⟩
  intro I hI
  by_contra hn
  obtain ⟨p, hp, hIp⟩ := Ideal.exists_le_maximal I hn
  have ha : annihilator R M ≤ p :=
    annihilator_le_of_mem_support (p := ⟨p, hp.isPrime⟩) (by rw [h]; trivial)
  exact hp.ne_top (top_unique ((I.smul_top_eq_top_iff_sup_annihilator_eq_top.mp hI) ▸
    sup_le hIp ha))

end Module
