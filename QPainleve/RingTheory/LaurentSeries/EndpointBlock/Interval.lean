/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.EndpointBlock.Filtration
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import Mathlib.Data.Int.Interval

/-!
# Signed interval coordinates at an endpoint

Every finite interval of the residue filtration has one independent scalar
per degree. In these coordinates the two boundary characters are diagonal.
-/

public noncomputable section

open QPainleve.LaurentSeries Submodule
open LinearMap (vanishingStep mem_vanishingStep)
open scoped LaurentSeries

namespace QPainleve.EndpointBlock

variable {m : ℕ} {R : Type*} [CommRing R]

private theorem exists_mem_step_coeff (R : Type*) [CommRing R] (m : ℕ) (s t : ℤ)
    (v : ℤ → R) :
    ∃ x ∈ vanishingStep (degreeCoeff R m) s, ∀ i ∈ Set.Ico s t, degreeCoeff R m i x = v i := by
  let x := ∑ i ∈ Finset.Ico s t, v i • monomial m (1 : Rˣ) 0 i
  have hx : x ∈ vanishingStep (degreeCoeff R m) s := by
    refine (mem_vanishingStep _).mpr fun k hk ↦ ?_
    unfold x
    rw [map_sum]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [map_smul, degreeCoeff_monomial_of_ne _ _ (hk.trans_le (Finset.mem_Ico.mp hi).1).ne,
        smul_zero]
  refine ⟨x, hx, fun k hk ↦ ?_⟩
  unfold x
  rw [map_sum, Finset.sum_eq_single_of_mem k (Finset.mem_Ico.mpr hk)]
  · simp
  · intro i _ hi
    rw [map_smul, degreeCoeff_monomial_of_ne _ _ (Ne.symm hi), smul_zero]

/-- Every window, including an empty one, has one copy of R per degree. -/
def intervalEquiv (R : Type*) [CommRing R] (m : ℕ) (s t : ℤ) :
    (vanishingStep (degreeCoeff R m) s).Subquotient (vanishingStep (degreeCoeff R m) t) ≃ₗ[R]
      (Set.Ico s t → R) :=
  LinearMap.vanishingIntervalEquiv (degreeCoeff R m) s t (exists_mem_step_coeff R m s t)

@[simp] theorem intervalEquiv_mk {s t : ℤ} (x : vanishingStep (degreeCoeff R m) s)
    (i : Set.Ico s t) :
    intervalEquiv R m s t (Submodule.Quotient.mk x) i = degreeCoeff R m i x.val := by
  rw [intervalEquiv, LinearMap.vanishingIntervalEquiv_mk]

variable {A : Module.End R (ZMod m → R⸨X⸩)} {c : ℤ → R}

/-- The diagonal action descends to interval coordinates without choosing a lift.
Apply to the two endpoint characters with their respective signed exponents. -/
theorem intervalEquiv_map_of_diagonal
    (ha : ∀ i x, degreeCoeff R m i (A x) = c i * degreeCoeff R m i x)
    {s t : ℤ}
    (x : (vanishingStep (degreeCoeff R m) s).Subquotient (vanishingStep (degreeCoeff R m) t))
    (i : Set.Ico s t) :
    intervalEquiv R m s t (Subquotient.map A
      (LinearMap.step_le_comap_of_diagonal ha s) (LinearMap.step_le_comap_of_diagonal ha t) x) i =
      c i * intervalEquiv R m s t x i :=
  LinearMap.vanishingIntervalEquiv_map_of_diagonal (degreeCoeff R m) s t
    (exists_mem_step_coeff R m s t) ha x i

end QPainleve.EndpointBlock
