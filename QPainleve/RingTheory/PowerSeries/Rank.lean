/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.PowerSeries.Jacobson
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-! # Reading the rank of a projective power series module on the special fiber -/

public section

open scoped PowerSeries Pointwise
open Submodule Module

namespace PowerSeries

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [IsScalarTower R R⟦X⟧ M]

/-- The rank at any prime on the formal disc is the rank of the special
fiber at the underlying coefficient prime. This holds pointwise even
when the rank is not constant on the base. -/
theorem rankAtStalk_eq_rankAtStalk_subquotient_X (P : Submodule R⟦X⟧ M)
    [Module.Finite R⟦X⟧ P] [Module.Flat R⟦X⟧ P]
    (x : PrimeSpectrum R⟦X⟧) :
    rankAtStalk P x = rankAtStalk (P.Subquotient ((X : R⟦X⟧) • P))
      (PrimeSpectrum.comap (algebraMap R R⟦X⟧) x) := by
  let I := Ideal.span {(X : R⟦X⟧)}
  let Q := R⟦X⟧ ⧸ I
  let V := P.Subquotient ((X : R⟦X⟧) • P)
  obtain ⟨m, hm, hx⟩ := Ideal.exists_le_maximal _ x.isPrime.ne_top
  have hm' : (⟨m, hm.isPrime⟩ : PrimeSpectrum R⟦X⟧) ∈
      Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, PrimeSpectrum.mem_zeroLocus]
    change I ≤ m
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ring.jacobson_le_of_isMaximal m (mem_jacobson_iff.mpr (by simp))
  obtain ⟨y, hy⟩ := hm'
  have hxy : x ≤ PrimeSpectrum.comap (algebraMap R⟦X⟧ Q) y := by
    change x ≤ PrimeSpectrum.comap (Ideal.Quotient.mk I) y
    rw [hy]
    exact hx
  have hc : PrimeSpectrum.comap (algebraMap R R⟦X⟧) x ≤
      PrimeSpectrum.comap (algebraMap R Q) y := by
    rw [IsScalarTower.algebraMap_eq R R⟦X⟧ Q]
    exact fun _ h ↦ hxy h
  let e : V ≃ₗ[R] (P ⧸ I • (⊤ : Submodule R⟦X⟧ P)) :=
    (quotEquivOfEq _ _ (by
      rw [← ideal_span_singleton_smul, comap_subtype_smul])).restrictScalars R
  let E := (quotientSpanXAlgEquiv R R).toLinearEquiv
  have : Module.Flat R Q := Module.Flat.of_linearEquiv E
  have : Module.Finite R Q := Module.Finite.equiv E.symm
  let W := P ⧸ I • (⊤ : Submodule R⟦X⟧ P)
  have : Module.Flat Q W :=
    Module.Flat.of_linearEquiv (I.isBaseChange_mkQ_smul_top P).equiv.symm
  have : Module.Flat R W := Module.Flat.trans R Q W
  have : Module.Finite Q W := Module.Finite.equiv (I.isBaseChange_mkQ_smul_top P).equiv
  have : Module.Finite R W := Module.Finite.trans Q W
  have : Module.Flat R V := Module.Flat.of_linearEquiv e
  have : Module.Finite R V := Module.Finite.equiv e.symm
  have hQ : Function.Surjective (algebraMap R Q) :=
    (bijective_algebraMap_of_linearEquiv E.symm).2
  have he := IsBaseChange.of_surjective_algebraMap hQ (f := e.toLinearMap) e.bijective
  rw [rankAtStalk_eq_of_le_of_finite_of_flat P hxy, rankAtStalk_eq_of_le_of_finite_of_flat V hc,
    ← rankAtStalk_isBaseChange (I.isBaseChange_mkQ_smul_top P),
    ← rankAtStalk_isBaseChange he]

end PowerSeries
