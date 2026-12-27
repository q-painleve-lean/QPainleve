/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Algebra.Frobenius.Socle
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Frobenius functionals on finite products and Artin algebras
-/

public section

open Module IsLocalRing Submodule

namespace LinearMap

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B] [Algebra k A] [Algebra k B]

/-- Pull a Frobenius functional back through an algebra isomorphism. -/
theorem IsFrobeniusFunctional.comp_algEquiv {φ : B →ₗ[k] k} (h : φ.IsFrobeniusFunctional)
    (e : A ≃ₐ[k] B) : (φ.comp e.toLinearMap).IsFrobeniusFunctional := by
  rw [isFrobeniusFunctional_iff]
  constructor
  · intro a ha
    apply e.injective
    rw [map_zero]
    apply h.eq_zero_of_forall_left
    intro b
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [← map_mul]
    exact ha b
  · intro b hb
    apply e.injective
    rw [map_zero]
    apply h.eq_zero_of_forall_right
    intro a
    obtain ⟨a, rfl⟩ := e.surjective a
    rw [← map_mul]
    exact hb a

/-- Frobenius functionals exist on a finite product precisely when they
exist on each factor. -/
theorem exists_isFrobeniusFunctional_pi_iff {ι : Type*} [Finite ι] (k : Type*)
    [CommSemiring k] (C : ι → Type*) [∀ i, Semiring (C i)] [∀ i, Algebra k (C i)] :
    (∃ φ : ((i : ι) → C i) →ₗ[k] k, φ.IsFrobeniusFunctional) ↔
      ∀ i, ∃ φ : C i →ₗ[k] k, φ.IsFrobeniusFunctional := by
  classical
  constructor
  · rintro ⟨φ, h⟩ i
    refine ⟨φ.comp (single k C i), isFrobeniusFunctional_iff.mpr ⟨?_, ?_⟩⟩
    · intro a ha
      have he : Pi.single i a = (0 : ∀ i, C i) := h.eq_zero_of_forall_left fun b ↦ by
        rw [← Pi.single_mul_left]
        exact ha (b i)
      simpa using congrFun he i
    · intro b hb
      have he : Pi.single i b = (0 : ∀ i, C i) := h.eq_zero_of_forall_right fun a ↦ by
        rw [← Pi.single_mul_right]
        exact hb (a i)
      simpa using congrFun he i
  · intro h
    choose φ hφ using h
    let := Fintype.ofFinite ι
    let f : ((i : ι) → C i) →ₗ[k] k := ∑ i, (φ i).comp (proj i)
    have hs (i : ι) (x : C i) : f (Pi.single i x) = φ i x := by
      simp only [coe_sum, coe_comp, coe_proj, Finset.sum_apply, Function.comp_apply,
        Function.eval, f]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp
    refine ⟨f, isFrobeniusFunctional_iff.mpr ⟨?_, ?_⟩⟩
    · intro a ha
      funext i
      exact (hφ i).eq_zero_of_forall_left fun b ↦ by rw [← hs, Pi.single_mul_right, ha]
    · intro b hb
      funext i
      exact (hφ i).eq_zero_of_forall_right fun a ↦ by rw [← hs, Pi.single_mul_left, hb]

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
