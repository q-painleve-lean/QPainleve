/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Algebra.Frobenius.Socle
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.LinearAlgebra.BilinearForm.Prod
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Frobenius functionals on finite products and Artin algebras
-/

public section

open Module IsLocalRing Submodule

namespace LinearMap

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B] [Algebra k A] [Algebra k B]

private theorem frobenius_iff_nondegenerate_mul (φ : A →ₗ[k] k) :
    φ.IsFrobeniusFunctional ↔ ((mul k A).compr₂ φ).Nondegenerate := by
  simp [isFrobeniusFunctional_iff, Nondegenerate, SeparatingLeft, SeparatingRight]

/-- Pull a Frobenius functional back through an algebra isomorphism. -/
theorem IsFrobeniusFunctional.comp_algEquiv {φ : B →ₗ[k] k} (h : φ.IsFrobeniusFunctional)
    (e : A ≃ₐ[k] B) : (φ.comp e.toLinearMap).IsFrobeniusFunctional := by
  have he : (mul k A).compr₂ (φ.comp e.toLinearMap) =
      BilinForm.congr e.symm.toLinearEquiv ((mul k B).compr₂ φ) := by
    ext x y
    simp
  rw [frobenius_iff_nondegenerate_mul] at h
  rw [frobenius_iff_nondegenerate_mul, he]
  exact BilinForm.Nondegenerate.congr e.symm.toLinearEquiv h

/-- Frobenius functionals exist on a finite product precisely when they
exist on each factor. -/
theorem exists_isFrobeniusFunctional_pi_iff {ι : Type*} [Finite ι] (k : Type*)
    [CommSemiring k] (C : ι → Type*) [∀ i, Semiring (C i)] [∀ i, Algebra k (C i)] :
    (∃ φ : ((i : ι) → C i) →ₗ[k] k, φ.IsFrobeniusFunctional) ↔
      ∀ i, ∃ φ : C i →ₗ[k] k, φ.IsFrobeniusFunctional := by
  classical
  let := Fintype.ofFinite ι
  rw [(lsum k C k).surjective.exists, Classical.skolem]
  refine exists_congr fun f ↦ ?_
  have he : (mul k (∀ i, C i)).compr₂ (lsum k C k f) =
      BilinForm.pi fun i ↦ (mul k (C i)).compr₂ (f i) := by
    ext x y
    simp [LinearMap.sum_apply]
  simp only [frobenius_iff_nondegenerate_mul, he, BilinForm.nondegenerate_pi_iff]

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
  have : Module.Finite k (B p) := Module.Finite.of_surjective (Algebra.linearMap A (B p)
    |>.restrictScalars k) (IsArtinianRing.localization_surjective p.asIdeal.primeCompl (B p))
  exact exists_isFrobeniusFunctional_iff_simple_socle k (B p)

end LinearMap
