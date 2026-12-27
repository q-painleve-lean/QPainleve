/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Polynomial
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Smooth.Basic
import TauCeti.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Where a polynomial admits a unit value

The coefficients cut out the complement of the image of the principal open.
When this image is the entire base, inverting the polynomial gives a
faithfully flat algebra with a universal unit value.
-/

public noncomputable section

open PrimeSpectrum

namespace MvPolynomial

variable {R S σ : Type*} [CommRing R] [CommRing S]

/-- The open image of the principal open of a polynomial in affine space. -/
def unitLocus (p : MvPolynomial σ R) : Set (PrimeSpectrum R) :=
  comap (C (σ := σ)) '' basicOpen p

theorem unitLocus_def (p : MvPolynomial σ R) :
    unitLocus p = comap (C (σ := σ)) '' basicOpen p := by rfl

theorem mem_unitLocus_iff (p : MvPolynomial σ R) (x : PrimeSpectrum R) :
    x ∈ unitLocus p ↔ ∃ i, p.coeff i ∉ x.asIdeal :=
  mem_image_comap_C_basicOpen p x

theorem isOpen_unitLocus (p : MvPolynomial σ R) : IsOpen (unitLocus p) :=
  isOpenMap_comap_C _ (basicOpen p).isOpen

/-- The open image commutes with arbitrary extension of scalars. -/
theorem unitLocus_map (f : R →+* S) (p : MvPolynomial σ R) :
    unitLocus (p.map f) = comap f ⁻¹' unitLocus p := by
  ext x
  simp only [Set.mem_preimage, mem_unitLocus_iff, coeff_map]
  rfl

/-- Description by nonvanishing after any map to a field. -/
theorem ker_mem_unitLocus_iff {K : Type*} [CommRing K] [IsDomain K]
    (f : R →+* K) (p : MvPolynomial σ R) :
    (⟨RingHom.ker f, RingHom.ker_isPrime f⟩ : PrimeSpectrum R) ∈ unitLocus p ↔ p.map f ≠ 0 := by
  rw [mem_unitLocus_iff]
  simp [MvPolynomial.ext_iff, coeff_map, RingHom.mem_ker]

/-- Over an infinite field one can test the geometric condition on values. -/
theorem ker_mem_unitLocus_iff_exists {K : Type*} [Field K] [Infinite K]
    (f : R →+* K) (p : MvPolynomial σ R) :
    (⟨RingHom.ker f, RingHom.ker_isPrime f⟩ : PrimeSpectrum R) ∈ unitLocus p ↔
      ∃ v, IsUnit (eval₂ f v p) := by
  rw [ker_mem_unitLocus_iff]
  simp only [isUnit_iff_ne_zero, ← eval_map]
  refine ⟨fun h ↦ exists_eval_ne_zero h, ?_⟩
  rintro ⟨v, hv⟩ he
  exact hv (by rw [he, map_zero])

/-- The universal algebra of unit values has precisely the indicated image. -/
theorem range_comap_away (p : MvPolynomial σ R) :
    Set.range (comap (algebraMap R (Localization.Away p))) = unitLocus p := by
  rw [IsScalarTower.algebraMap_eq R (MvPolynomial σ R), comap_comp, Set.range_comp,
    localization_away_comap_range _ p]
  rfl

theorem smooth_away [Finite σ] (p : MvPolynomial σ R) :
    Algebra.Smooth R (Localization.Away p) := by
  have : Algebra.Smooth R (MvPolynomial σ R) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth (MvPolynomial σ R) (Localization.Away p) :=
    Algebra.Smooth.of_isLocalization_Away p
  exact Algebra.Smooth.comp R (MvPolynomial σ R) _

theorem faithfullyFlat_away_iff (p : MvPolynomial σ R) :
    Module.FaithfullyFlat R (Localization.Away p) ↔ unitLocus p = Set.univ := by
  rw [← range_comap_away, Set.range_eq_univ]
  exact ⟨fun _ ↦ comap_surjective_of_faithfullyFlat, Module.FaithfullyFlat.of_comap_surjective⟩

/-- A unit value places the entire image of the coefficient morphism in the open. -/
theorem range_comap_subset_unitLocus (f : R →+* S) {p : MvPolynomial σ R} {v : σ → S}
    (hv : IsUnit (eval₂ f v p)) : Set.range (comap f) ⊆ unitLocus p := by
  rintro _ ⟨y, rfl⟩
  refine ⟨comap (eval₂Hom f v) y, ?_, ?_⟩
  · exact Ideal.notMem_of_isUnit y.asIdeal hv
  · rw [← comap_comp_apply, eval₂Hom_comp_C]

/-- A unit value over a faithfully flat algebra forces the open to cover the base. -/
theorem unitLocus_eq_univ_of_isUnit [Algebra R S] [Module.FaithfullyFlat R S]
    {p : MvPolynomial σ R} {v : σ → S} (hv : IsUnit (aeval v p)) :
    unitLocus p = Set.univ := by
  apply Set.eq_univ_of_univ_subset
  rw [← Set.range_eq_univ.mpr (comap_surjective_of_faithfullyFlat (A := R) (B := S))]
  exact range_comap_subset_unitLocus _ (v := v) hv

/-- The images of the variables in the universal localization give a unit value. -/
theorem isUnit_aeval_away (p : MvPolynomial σ R) :
    IsUnit (aeval (algebraMap (MvPolynomial σ R) (Localization.Away p) ∘ X) p) := by
  have he := aeval_unique (IsScalarTower.toAlgHom R (MvPolynomial σ R) (Localization.Away p))
  erw [← he]
  exact IsLocalization.Away.algebraMap_isUnit p

end MvPolynomial
