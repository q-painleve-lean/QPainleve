/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Support
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.RingTheory.Coprime.Lemmas

/-! # Invertibility of a scalar on the support of a module -/

public section

open scoped Pointwise

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A scalar avoiding every prime in the support acts bijectively, even on an
infinitely generated module. -/
theorem bijective_smul_of_support_subset_basicOpen {r : R}
    (h : support R M ⊆ PrimeSpectrum.basicOpen r) :
    Function.Bijective (r • · : M → M) := by
  apply TauCeti.bijective_smul_of_forall_exists_isCoprime_smul_eq_zero
  intro m
  let I := (R ∙ m).annihilator
  have htop : Ideal.span {r} ⊔ I = ⊤ := by
    by_contra hn
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hn
    exact h (a := ⟨P, hP.isPrime⟩)
      (mem_support_iff_exists_annihilator.mpr ⟨m, le_sup_right.trans hle⟩)
      (hle (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton r))))
  obtain ⟨s, b, hb, e⟩ :=
    Ideal.mem_span_singleton_sup.mp (htop.ge (show (1 : R) ∈ (⊤ : Ideal R) from Submodule.mem_top))
  exact ⟨b, ⟨s, 1, by simpa using e⟩, (Submodule.mem_annihilator_span_singleton m b).mp hb⟩

end Module
