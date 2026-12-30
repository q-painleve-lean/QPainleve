/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.PseudoCoherent.FaithfullyFlat
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-! # Loci of bounds on finite projective resolutions -/

public section

universe u v

open TensorProduct LinearMap

namespace TauCeti.Module

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The primes where the localized module admits a resolution of length at most `n` by
finite projective modules. -/
def fpdLocus (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] (n : ℕ) :
    Set (PrimeSpectrum R) :=
  {p | IsFPD (Localization.AtPrime p.asIdeal) ((Localization.AtPrime p.asIdeal) ⊗[R] M) n}

/-- Membership is the finite projective resolution condition after tensoring with the
local ring at the prime. -/
theorem mem_fpdLocus_iff (p : PrimeSpectrum R) (n : ℕ) :
    p ∈ fpdLocus R M n ↔
      IsFPD (Localization.AtPrime p.asIdeal) ((Localization.AtPrime p.asIdeal) ⊗[R] M) n :=
  Iff.rfl

/-- Test the bound using any models of the local ring and the localized module at `p`. -/
theorem mem_fpdLocus_iff_of_isLocalization (p : PrimeSpectrum R)
    (Rₚ : Type*) [CommRing Rₚ] [Algebra R Rₚ] [IsLocalization.AtPrime Rₚ p.asIdeal]
    {Mₚ : Type*} [AddCommGroup Mₚ] [Module R Mₚ] (f : M →ₗ[R] Mₚ)
    [IsLocalizedModule p.asIdeal.primeCompl f] [Module Rₚ Mₚ] [IsScalarTower R Rₚ Mₚ]
    (n : ℕ) : p ∈ fpdLocus R M n ↔ IsFPD Rₚ Mₚ n := by
  let A := Localization.AtPrime p.asIdeal
  let e := IsLocalization.algEquiv p.asIdeal.primeCompl A Rₚ
  let := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower R A Rₚ := IsScalarTower.of_algebraMap_eq fun r ↦ (e.commutes r).symm
  have : Module.FaithfullyFlat A Rₚ :=
    RingHom.faithfullyFlat_algebraMap_iff.mp (.of_bijective e.bijective)
  have h := (isLocalizedModule_iff_isBaseChange p.asIdeal.primeCompl Rₚ f).mp inferInstance
  let i := AlgebraTensorModule.cancelBaseChange R A Rₚ Rₚ M ≪≫ₗ h.equiv
  rw [mem_fpdLocus_iff, ← isFPD_baseChange_iff (R := A) (M := A ⊗[R] M) Rₚ]
  exact ⟨IsFPD.of_equiv i, IsFPD.of_equiv i.symm⟩

/-- Test the bound by tensoring with any local ring at `p`, for example a scheme stalk. -/
theorem mem_fpdLocus_iff_tensor (p : PrimeSpectrum R)
    (Rₚ : Type*) [CommRing Rₚ] [Algebra R Rₚ] [IsLocalization.AtPrime Rₚ p.asIdeal]
    (n : ℕ) : p ∈ fpdLocus R M n ↔ IsFPD Rₚ (Rₚ ⊗[R] M) n :=
  mem_fpdLocus_iff_of_isLocalization p Rₚ (TensorProduct.mk R Rₚ M 1) n

/-- Increasing the length bound enlarges the locus. -/
theorem monotone_fpdLocus : Monotone (fpdLocus R M) :=
  fun _ _ h _ hp ↦ IsFPD.mono hp h

/-- A global bound on a finite projective resolution holds at every prime. -/
theorem fpdLocus_eq_univ {n : ℕ} (h : IsFPD R M n) : fpdLocus R M n = Set.univ := by
  refine Set.eq_univ_of_forall fun p ↦ ?_
  have : Module.Flat R (Localization.AtPrime p.asIdeal) :=
    IsLocalization.flat _ p.asIdeal.primeCompl
  exact h.baseChange (Localization.AtPrime p.asIdeal)

/-- For a finite module the zero bound cuts out the free locus. -/
@[simp] theorem fpdLocus_zero [Module.Finite R M] :
    fpdLocus R M 0 = Module.freeLocus R M := by
  ext p
  rw [Module.mem_freeLocus_iff_tensor p (Localization.AtPrime p.asIdeal)]
  constructor
  · intro h
    obtain ⟨_, _⟩ := IsFPD.zero_iff.mp h
    exact Module.free_of_flat_of_isLocalRing
  · intro h
    exact IsFPD.of_projective

/-- A finite projective presentation lowers a positive bound by one on the kernel. -/
theorem fpdLocus_succ_of_surjective {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] {f : P →ₗ[R] M}
    (hf : Function.Surjective f) (n : ℕ) :
    fpdLocus R M (n + 1) = fpdLocus R (ker f) n := by
  ext p
  let S := Localization.AtPrime p.asIdeal
  have : Module.Flat R S := IsLocalization.flat S p.asIdeal.primeCompl
  have hs : Function.Surjective (AlgebraTensorModule.lTensor S S f) :=
    LinearMap.lTensor_surjective S hf
  change IsFPD S (S ⊗[R] M) (n + 1) ↔ IsFPD S (S ⊗[R] ker f) n
  rw [IsFPD.succ_iff_ker hs]
  exact ⟨IsFPD.of_equiv (tensorKerEquiv S S f).symm, IsFPD.of_equiv (tensorKerEquiv S S f)⟩

/-- Linearly equivalent modules have the same finite projective dimension loci. -/
theorem fpdLocus_congr {N : Type*} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (n : ℕ) : fpdLocus R M n = fpdLocus R N n := by
  ext p
  let e' := LinearEquiv.baseChange R (Localization.AtPrime p.asIdeal) _ _ e
  exact ⟨IsFPD.of_equiv e', IsFPD.of_equiv e'.symm⟩

/-- These loci commute with arbitrary flat base change. The induced map of local
rings at each prime of `S` is faithfully flat. -/
theorem comap_fpdLocus (S : Type*) [CommRing S] [Algebra R S] [Module.Flat R S] (n : ℕ) :
    PrimeSpectrum.comap (algebraMap R S) ⁻¹' fpdLocus R M n = fpdLocus S (S ⊗[R] M) n := by
  ext q
  let p := (PrimeSpectrum.comap (algebraMap R S) q).asIdeal
  have : q.asIdeal.LiesOver p := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver p q.asIdeal
  let A := Localization.AtPrime p
  let B := Localization.AtPrime q.asIdeal
  let e := AlgebraTensorModule.cancelBaseChange R A B B M ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange R S B B M).symm
  change IsFPD A (A ⊗[R] M) n ↔ IsFPD B (B ⊗[S] (S ⊗[R] M)) n
  rw [← isFPD_baseChange_iff (R := A) (M := A ⊗[R] M) B]
  exact ⟨IsFPD.of_equiv e, IsFPD.of_equiv e.symm⟩

open TauCeti.Huber

private theorem isOpen_and_eq_univ_iff_aux (M : Type u) [AddCommGroup M] [Module R M]
    (n : ℕ) (hM : IsPseudoCoherentOver R M (n + 1)) :
    IsOpen (fpdLocus R M n) ∧ (fpdLocus R M n = Set.univ ↔ IsFPD R M n) := by
  induction n generalizing M with
  | zero =>
    have : Module.FinitePresentation R M := IsPseudoCoherentOver.one_iff.mp (by simpa using hM)
    rw [fpdLocus_zero, Module.freeLocus_eq_univ_iff, IsFPD.zero_iff, and_iff_right
      (inferInstance : Module.Finite R M)]
    exact ⟨Module.isOpen_freeLocus, Iff.rfl⟩
  | succ n ih =>
    have := hM.finite
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    rw [fpdLocus_succ_of_surjective hf, IsFPD.succ_iff_ker hf]
    rw [Nat.cast_succ] at hM
    exact ih (ker f) (hM.ker_of_projective hf)

private theorem isOpen_and_eq_univ_iff (n : ℕ) (hM : IsPseudoCoherentOver R M (n + 1)) :
    IsOpen (fpdLocus R M n) ∧ (fpdLocus R M n = Set.univ ↔ IsFPD R M n) := by
  have := hM.finite
  have : Small.{u} M := Module.Finite.small.{u} R M
  let e := Shrink.linearEquiv.{u} R M
  rw [← fpdLocus_congr e, ← show IsFPD R (Shrink.{u} M) n ↔ IsFPD R M n from
    ⟨IsFPD.of_equiv e, IsFPD.of_equiv e.symm⟩]
  exact isOpen_and_eq_univ_iff_aux _ _ (hM.of_equiv e.symm)

/-- The locus of a resolution bound is open if the module is pseudocoherent through
one more step. After taking `n` kernels this is openness of the free locus. -/
theorem isOpen_fpdLocus (n : ℕ) (hM : IsPseudoCoherentOver R M (n + 1)) :
    IsOpen (fpdLocus R M n) :=
  (isOpen_and_eq_univ_iff n hM).1

/-- For an `(n + 1)`-pseudocoherent module, a uniform local bound `n` on the length
of a finite projective resolution holds globally. -/
theorem fpdLocus_eq_univ_iff (n : ℕ) (hM : IsPseudoCoherentOver R M (n + 1)) :
    fpdLocus R M n = Set.univ ↔ IsFPD R M n :=
  (isOpen_and_eq_univ_iff n hM).2

/-- A bound holds after inverting `f` precisely when it holds throughout `D(f)`.
Only the localized module needs to be pseudocoherent through the next step. -/
theorem isFPD_away_iff (S : Type*) [CommRing S] [Algebra R S]
    (f : R) [IsLocalization.Away f S] (n : ℕ)
    (hM : IsPseudoCoherentOver S (S ⊗[R] M) (n + 1)) :
    IsFPD S (S ⊗[R] M) n ↔
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) ⊆ fpdLocus R M n := by
  have : Module.Flat R S := IsLocalization.flat S (Submonoid.powers f)
  rw [← fpdLocus_eq_univ_iff n hM, ← comap_fpdLocus, Set.preimage_eq_univ_iff,
    PrimeSpectrum.localization_away_comap_range S f]

end TauCeti.Module
