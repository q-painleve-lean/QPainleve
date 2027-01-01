/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Spectrum.Prime.Rank.Reduction
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.PowerSeries.Jacobson

/-! # Reading the rank of a finite flat power series module on the special fiber -/

public section

open scoped PowerSeries Pointwise
open Submodule Module

open PowerSeries

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [IsScalarTower R R⟦X⟧ M]

/-- The rank at any prime on the formal disc is the rank of the special
fiber at the underlying coefficient prime. This holds pointwise even
when the rank is not constant on the base. -/
theorem Module.rankAtStalk_eq_rankAtStalk_quotient_X (M : Type*) [AddCommGroup M]
    [Module R M] [Module R⟦X⟧ M] [IsScalarTower R R⟦X⟧ M]
    [Module.Finite R⟦X⟧ M] [Module.Flat R⟦X⟧ M]
    (x : PrimeSpectrum R⟦X⟧) :
    rankAtStalk M x = rankAtStalk (R := R)
      (M ⧸ Ideal.span {(X : R⟦X⟧)} • (⊤ : Submodule R⟦X⟧ M))
      (PrimeSpectrum.comap (algebraMap R R⟦X⟧) x) := by
  apply rankAtStalk_eq_rankAtStalk_quotient_of_le_jacobson M
  · rw [Ideal.span_singleton_le_iff_mem, mem_jacobson_iff]
    simp
  · exact bijective_algebraMap_of_linearEquiv (quotientSpanXAlgEquiv R R).symm.toLinearEquiv

/-- The submodule version identifies the special fiber as the subquotient
by the image of multiplication by the variable. -/
theorem Submodule.rankAtStalk_eq_rankAtStalk_subquotient_X (P : Submodule R⟦X⟧ M)
    [Module.Finite R⟦X⟧ P] [Module.Flat R⟦X⟧ P]
    (x : PrimeSpectrum R⟦X⟧) :
    rankAtStalk P x = rankAtStalk (P.Subquotient ((X : R⟦X⟧) • P))
      (PrimeSpectrum.comap (algebraMap R R⟦X⟧) x) := by
  let I := Ideal.span {(X : R⟦X⟧)}
  let V := P.Subquotient ((X : R⟦X⟧) • P)
  let e : V ≃ₗ[R] (P ⧸ I • (⊤ : Submodule R⟦X⟧ P)) :=
    (quotEquivOfEq _ _ (by
      rw [← ideal_span_singleton_smul, comap_subtype_smul])).restrictScalars R
  rw [rankAtStalk_eq_of_equiv e, rankAtStalk_eq_rankAtStalk_quotient_X]
