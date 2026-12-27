/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Algebra.Frobenius.Product
public import QPainleve.Algebra.Algebra.Frobenius.Socle
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.QuasiFinite.Basic

/-!
# Frobenius functionals and local socles of Artin algebras
-/

public section

open Module IsLocalRing Submodule

namespace LinearMap

/-- For an arbitrary commutative finite-dimensional algebra, test the
socle at every local factor, including those with larger residue fields. -/
theorem exists_isFrobeniusFunctional_iff_localizations (k A : Type*) [Field k]
    [CommRing A] [Algebra k A] [FiniteDimensional k A] :
    (∃ φ : A →ₗ[k] k, φ.IsFrobeniusFunctional) ↔
      ∀ p : PrimeSpectrum A,
        let B := Localization.AtPrime p.asIdeal
        IsSimpleModule B (torsionBySet B B (maximalIdeal B)) := by
  have : IsArtinianRing A := .of_finite k A
  let B (p : PrimeSpectrum A) := Localization.AtPrime p.asIdeal
  let e : A ≃ₐ[k] (∀ p, B p) := (PrimeSpectrum.toPiLocalizationEquiv A).restrictScalars k
  trans ∃ φ : ((p : PrimeSpectrum A) → B p) →ₗ[k] k, φ.IsFrobeniusFunctional
  · exact ⟨fun ⟨_, h⟩ ↦ ⟨_, h.comp_algEquiv e.symm⟩, fun ⟨_, h⟩ ↦ ⟨_, h.comp_algEquiv e⟩⟩
  rw [exists_isFrobeniusFunctional_pi_iff]
  apply forall_congr'
  intro p
  have : Module.Finite A (B p) := Module.Finite.of_quasiFinite
  have : Module.Finite k (B p) := Module.Finite.trans A (B p)
  exact exists_isFrobeniusFunctional_iff_simple_socle k (B p)

end LinearMap
