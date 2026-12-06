/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Derivation.Ideal
public import TauCeti.RingTheory.Ideal.Order.Basic

/-!
# Detecting local order one by a derivation

A derivation which is nonzero modulo a prime on an element detects a linear term at that prime.
-/

public section

namespace Derivation

/-- A principal ideal has order at most one at a prime where a derivative of its generator
does not vanish. -/
theorem orderAt_span_singleton_le_one {A B : Type*} [CommSemiring A] [CommRing B] [Algebra A B]
    (d : Derivation A B B) (a : B) (p : PrimeSpectrum B) (hd : d a ∉ p.asIdeal) :
    (Ideal.span {a}).orderAt p ≤ 1 := by
  by_contra! h
  have h₂ : (2 : ℕ∞) ≤ (Ideal.span {a}).orderAt p :=
    (ENat.natCast_add_one_le_iff (m := 1)).mpr h
  have haP : a ∈ p.asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).mp ((Ideal.one_le_orderAt_iff _ _).mp h.le)
  let L := Localization.AtPrime p.asIdeal
  have hloc := (Ideal.natCast_le_orderAt_iff _ p 2).mp h₂
    (Ideal.mem_map_of_mem (algebraMap B L) (Ideal.mem_span_singleton_self a))
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal L, ← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff p.asIdeal.primeCompl L] at hloc
  obtain ⟨s, hs, hsa⟩ := hloc
  have h := d.apply_mem_of_mem_sq hsa
  rw [d.leibniz, smul_eq_mul, smul_eq_mul] at h
  exact (p.isPrime.mem_or_mem ((p.asIdeal.add_mem_iff_left
    (p.asIdeal.mul_mem_right _ haP)).mp h)).elim hs hd

end Derivation
