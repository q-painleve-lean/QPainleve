/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! # Images of maps of prime spectra -/

public section

namespace PrimeSpectrum

/-- A point factoring through an algebra has underlying prime in its image. -/
theorem _root_.AlgHom.comap_mem_range_comap_algebraMap {R S A : Type*}
    [CommSemiring R] [CommSemiring S] [CommSemiring A] [Algebra R S] [Algebra R A]
    (f : S →ₐ[R] A) (p : PrimeSpectrum A) :
    comap (algebraMap R A) p ∈ Set.range (comap (algebraMap R S)) := by
  refine ⟨comap f.toRingHom p, ?_⟩
  rw [← comap_comp_apply]
  exact congrArg (fun g : R →+* A ↦ comap g p) f.comp_algebraMap

universe u

/-- A predicate on the spectrum holds everywhere if and only if it
holds at the point of every field-valued algebra over the ring. -/
theorem forall_iff_forall_comap_bot {R : Type u} [CommRing R] (P : PrimeSpectrum R → Prop) :
    (∀ x, P x) ↔ ∀ (K : Type u) [Field K] [Algebra R K],
      P (comap (algebraMap R K) ⟨⊥, Ideal.isPrime_bot⟩) := by
  refine ⟨fun h _ _ _ ↦ h _, fun h x ↦ ?_⟩
  have he : comap (algebraMap R x.asIdeal.ResidueField) ⟨⊥, Ideal.isPrime_bot⟩ = x :=
    Set.mem_singleton_iff.mp ((PrimeSpectrum.residueField_comap x).le ⟨_, rfl⟩)
  exact he ▸ h x.asIdeal.ResidueField

end PrimeSpectrum
