/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Jet.Diagonal
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Completion
public import QPainleve.RingTheory.PowerSeries.PolynomialCompletion
public import QPainleve.Algebra.Module.Filtration.Polynomial.Completion
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Length

/-!
# Completed positive steps

Simultaneous approximation splits the power series extension of a finite
projective polynomial lattice into the completions of the individual rows.
-/

public noncomputable section

open scoped PowerSeries Pointwise
open Polynomial Submodule AdicCompletion

namespace QPainleve

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

local notation "z" => (X : R[X])
local notation "I" => Ideal.span (singleton z : Set R[X])
local notation "Pos" => {i // 0 < b i}
local notation "P" => positiveStep ha hs

/-- A whole number of periods on the completed row gives the power series
multiple of the entire completion, including non-polynomial elements. -/
theorem range_map_inclusion_positiveStep_powerSeries
    (hsur : Function.Surjective fun x : M ↦ z • x)
    (i : Pos) (n : ℤ) (k : ℕ) (hl : P i (n + k • b i) ≤ P i n) :
    letI := powerSeriesModuleAdicCompletion R ↥(P i (n + k • b i))
    letI := powerSeriesModuleAdicCompletion R ↥(P i n)
    letI := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P i (n + k • b i)) ↥(P i n)
    LinearMap.range ((AdicCompletion.map I (Submodule.inclusion hl)).restrictScalars R⟦X⟧) =
      (PowerSeries.X : R⟦X⟧) ^ k • (⊤ : Submodule R⟦X⟧ (AdicCompletion I (P i n))) := by
  let := powerSeriesModuleAdicCompletion R ↥(P i (n + k • b i))
  let := powerSeriesModuleAdicCompletion R ↥(P i n)
  have := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P i (n + k • b i)) ↥(P i n)
  have := isScalarTower_powerSeriesModuleAdicCompletion R ↥(P i n)
  ext x
  have he := SetLike.ext_iff.mp (range_map_inclusion_positiveStep ha hs hsur i n k hl) x
  have hsm (y : AdicCompletion I (P i n)) : (PowerSeries.X : R⟦X⟧) ^ k • y = z ^ k • y := by
    rw [← algebraMap_smul R⟦X⟧ (z ^ k), map_pow]
    rw [show algebraMap R[X] R⟦X⟧ z = PowerSeries.X from Polynomial.coe_X]
  simpa only [restrictScalars_mem, LinearMap.mem_range, LinearMap.restrictScalars_apply,
    mem_smul_pointwise_iff_exists, mem_top, true_and, hsm] using he

/-- A single completed row is finite projective as soon as the variable
acts injectively on it and its first quotient is finite projective. -/
theorem finite_projective_positiveStepCompletion (i : Pos) (n : ℤ)
    (hreg : IsSMulRegular (P i n) z)
    [Module.Finite R ((P i n).Subquotient (z • P i n))]
    [Module.Projective R ((P i n).Subquotient (z • P i n))] :
    letI := powerSeriesModuleAdicCompletion R ↥(P i n)
    Module.Finite R⟦X⟧ (AdicCompletion I ↥(P i n)) ∧
      Module.Projective R⟦X⟧ (AdicCompletion I ↥(P i n)) := by
  have he : (z • P i n).comap (P i n).subtype = z • ⊤ := by
    rw [← map_lsmul_eq_smul, TauCeti.comap_subtype_map_lsmul, TauCeti.range_lsmul_eq_smul_top]
  let e := (quotEquivOfEq _ _ he).restrictScalars R
  have := Module.Finite.equiv e
  have := Module.Projective.of_equiv e
  exact finite_projective_powerSeriesModuleAdicCompletion_of_quotSMulTop R _ hreg

variable (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x)
    [Finite {i // 0 < b i}] {d : {i // 0 < b i} → ℤ}
    (hD : Function.Surjective (filtrationDiagonal (fun i : {i // 0 < b i} ↦ F i) d))
    (c : {i // 0 < b i} → ℤ) (H : Submodule R[X] M) [Module.Finite R[X] H]
    [Module.Projective R[X] H] (hH : H = ⨅ i, positiveStep ha hs i (c i))

local notation "row(" i ")" => positiveStep ha hs i (c i)

include hz hD in
/-- The diagonal into the completed rows at a cut realizes the power
series extension of the simultaneous polynomial lattice. -/
theorem isBaseChange_positiveStepCompletion :
    letI := fun i : Pos ↦ powerSeriesModuleAdicCompletion R ↥row(i)
    letI := fun i : Pos ↦ isScalarTower_powerSeriesModuleAdicCompletion R ↥row(i)
    IsBaseChange R⟦X⟧ (LinearMap.pi fun i : Pos ↦ (of I ↥row(i)).comp
      (Submodule.inclusion (show H ≤ row(i) from hH.le.trans (iInf_le _ i)))) := by
  subst H
  apply isBaseChange_powerSeries_pi_of_bijective _ _
    (isBaseChange_powerSeries_of _ _ (ofTensorProduct_bijective_of_finite_projective _ _))
  exact bijective_pi_map_of_bijective_reduceModIdeal _ _
    (Subquotient.bijective_pi_reduceModIdeal_inclusion _ z hz.1 (.inr hz.2)
      (surjective_restriction_positiveStep_of_diagonal hz ha hs hD c))

end QPainleve
