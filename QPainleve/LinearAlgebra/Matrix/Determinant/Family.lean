/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Matrix.Determinant.UnitLocus
public import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Invertibility for linear matrix evaluations after scalar extension

A linear evaluation on a module with a finite generating family can be
tested by one polynomial, even when the generators satisfy relations.
-/

public noncomputable section

open MvPolynomial PrimeSpectrum Matrix TensorProduct

namespace LinearMap

universe u v

variable {R : Type u} [CommRing R] {M n : Type*} [AddCommGroup M] [Module R M]
    {σ : Type v} {S : Type*} [CommRing S] [Algebra R S]

variable {m : Type*}

/-- Extend the domain by tensor product and the entries in the target by the algebra map. -/
def matrixBaseChange (S : Type*) [CommRing S] [Algebra R S] (E : M →ₗ[R] Matrix m n R) :
    S ⊗[R] M →ₗ[S] Matrix m n S :=
  ((Algebra.linearMap R S).mapMatrix.comp E).liftBaseChange S

theorem matrixBaseChange_tmul (E : M →ₗ[R] Matrix m n R) (s : S) (x : M) :
    E.matrixBaseChange S (s ⊗ₜ[R] x) = s • (E x).map (algebraMap R S) := by
  rw [matrixBaseChange, liftBaseChange_tmul]
  rfl

/-- Under any base change the image is spanned by the evaluations of generators. -/
theorem range_matrixBaseChange (S : Type*) [CommRing S] [Algebra R S]
    (E : M →ₗ[R] Matrix m n R) {v : σ → M} (hv : Submodule.span R (Set.range v) = ⊤) :
    range (E.matrixBaseChange S) =
      Submodule.span S (Set.range fun i ↦ (E (v i)).map (algebraMap R S)) := by
  rw [range_eq_map, ← TauCeti.span_one_tmul_eq_top (A := S) hv, Submodule.map_span,
    ← Set.range_comp]
  simp only [Function.comp_def, matrixBaseChange_tmul, one_smul]

variable [Fintype n] [DecidableEq n] [Fintype σ] (E : M →ₗ[R] Matrix n n R)
    {v : σ → M} (hv : Submodule.span R (Set.range v) = ⊤)

include hv

/-- At every geometric point the determinant open detects whether the
extended module contains an element with invertible evaluation. -/
theorem ker_mem_detLinearCombination_iff {K : Type*} [Field K] [Infinite K] [Algebra R K] :
    (⟨RingHom.ker (algebraMap R K), RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
        unitLocus (detLinearCombination (E ∘ v)) ↔
      ∃ x, IsUnit (E.matrixBaseChange K x) := by
  rw [ker_mem_unitLocus_detLinearCombination_iff, Function.comp_def,
    ← range_matrixBaseChange K E hv]
  simp

/-- The determinant open covers the base exactly when an element with
invertible evaluation exists after a smooth faithfully flat extension. -/
theorem unitLocus_eq_univ_iff_exists_smooth :
    unitLocus (detLinearCombination (E ∘ v)) = Set.univ ↔
      ∃ (T : Type (max u v)) (_ : CommRing T) (_ : Algebra R T),
        Algebra.Smooth R T ∧ Module.FaithfullyFlat R T ∧
          ∃ x, IsUnit (E.matrixBaseChange T x) := by
  constructor
  · intro h
    let T := Localization.Away (detLinearCombination (E ∘ v))
    obtain ⟨hs, hf, G, hG, hu⟩ := exists_isUnit_span_away (E ∘ v)
    refine ⟨T, inferInstance, inferInstance, hs, hf.mpr h, ?_⟩
    have hg : G ∈ range (E.matrixBaseChange T) := by
      rw [range_matrixBaseChange T E hv]
      exact hG
    obtain ⟨x, rfl⟩ := hg
    exact ⟨x, hu⟩
  · rintro ⟨T, _, _, _, _, x, hx⟩
    apply unitLocus_detLinearCombination_eq_univ (S := T)
    refine ⟨_, ?_, hx⟩
    rw [Function.comp_def, ← range_matrixBaseChange T E hv]
    exact mem_range_self _ _

/-- Changing the finite generators does not change the open subscheme. -/
theorem unitLocus_detLinearCombination_eq {τ : Type*} [Fintype τ] {w : τ → M}
    (hw : Submodule.span R (Set.range w) = ⊤) :
    unitLocus (detLinearCombination (E ∘ v)) = unitLocus (detLinearCombination (E ∘ w)) := by
  ext x
  let K := AlgebraicClosure x.asIdeal.ResidueField
  have he : x = (⟨RingHom.ker (algebraMap R K), RingHom.ker_isPrime _⟩ : PrimeSpectrum R) := by
    apply PrimeSpectrum.ext
    change x.asIdeal = RingHom.ker (algebraMap R K)
    rw [IsScalarTower.algebraMap_eq R x.asIdeal.ResidueField K,
      RingHom.ker_comp_of_injective _ (algebraMap x.asIdeal.ResidueField K).injective,
      Ideal.ker_algebraMap_residueField]
  rw [he, ker_mem_detLinearCombination_iff E hv, ker_mem_detLinearCombination_iff E hw]

end LinearMap
