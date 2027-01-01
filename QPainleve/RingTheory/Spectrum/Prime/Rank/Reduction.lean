/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Flat.Stability
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.Dimension.BaseChange

/-! # Rank along a section defined by a Jacobson ideal -/

public section

namespace Module

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- If reduction along a Jacobson ideal recovers the coefficient ring,
the rank of a finite flat module at any prime can be read on the section
at the corresponding coefficient prime. -/
theorem rankAtStalk_eq_rankAtStalk_quotient_of_le_jacobson
    (M : Type*) [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    [Module.Finite A M] [Flat A M] {I : Ideal A} (hI : I ≤ Ring.jacobson A)
    (hQ : Function.Bijective (algebraMap R (A ⧸ I))) (x : PrimeSpectrum A) :
    rankAtStalk M x = rankAtStalk (R := R) (M ⧸ I • (⊤ : Submodule A M))
      (PrimeSpectrum.comap (algebraMap R A) x) := by
  let Q := A ⧸ I
  obtain ⟨m, hm, hx⟩ := Ideal.exists_le_maximal _ x.isPrime.ne_top
  have hm' : (⟨m, hm.isPrime⟩ : PrimeSpectrum A) ∈
      Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, PrimeSpectrum.mem_zeroLocus]
    change I ≤ m
    exact hI.trans (Ring.jacobson_le_of_isMaximal m)
  obtain ⟨y, hy⟩ := hm'
  have hxy : x ≤ PrimeSpectrum.comap (algebraMap A Q) y := by
    change x ≤ PrimeSpectrum.comap (Ideal.Quotient.mk I) y
    rw [hy]
    exact hx
  have hc : PrimeSpectrum.comap (algebraMap R A) x ≤
      PrimeSpectrum.comap (algebraMap R Q) y := by
    rw [IsScalarTower.algebraMap_eq R A Q]
    exact fun _ h ↦ hxy h
  let E : R ≃ₗ[R] Q := LinearEquiv.ofBijective (Algebra.linearMap R Q) hQ
  have : Flat R Q := Flat.of_linearEquiv E.symm
  have : Module.Finite R Q := Module.Finite.equiv E
  let W := M ⧸ I • (⊤ : Submodule A M)
  have hw := I.isBaseChange_mkQ_smul_top M
  have : Flat Q W := Flat.isBaseChange A Q M W hw
  have : Flat R W := Flat.trans R Q W
  have : Module.Finite Q W := hw.finite
  have : Module.Finite R W := Module.Finite.trans Q W
  have he := IsBaseChange.of_surjective_algebraMap hQ.2
    (f := LinearMap.id (M := W) (R := R)) Function.bijective_id
  rw [rankAtStalk_eq_of_le_of_finite_of_flat M hxy, rankAtStalk_eq_of_le_of_finite_of_flat W hc,
    ← rankAtStalk_isBaseChange hw, ← rankAtStalk_isBaseChange he]

end Module
