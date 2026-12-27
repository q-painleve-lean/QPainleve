/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.MvPolynomial.UnitLocus
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Invertible elements in a linear family of matrices

The family can be any finite generating list. The open image detects
invertibility over geometric fields, including above finite residue fields.
-/

public noncomputable section

open MvPolynomial PrimeSpectrum

namespace Matrix

variable {R S σ n : Type*} [CommRing R] [CommRing S] [Fintype σ] [Fintype n] [DecidableEq n]

/-- Determinant of the universal linear combination of a family of square matrices. -/
def detLinearCombination (A : σ → Matrix n n R) : MvPolynomial σ R :=
  (∑ i, (X i : MvPolynomial σ R) • (A i).map (C (σ := σ))).det

theorem detLinearCombination_def (A : σ → Matrix n n R) :
    detLinearCombination A = (∑ i, (X i : MvPolynomial σ R) • (A i).map (C (σ := σ))).det := by rfl

@[simp]
theorem eval₂_detLinearCombination (f : R →+* S) (v : σ → S) (A : σ → Matrix n n R) :
    eval₂ f v (detLinearCombination A) = (∑ i, v i • (A i).map f).det := by
  change eval₂Hom f v _ = _
  rw [detLinearCombination, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.sum_apply]

@[simp]
theorem map_detLinearCombination (f : R →+* S) (A : σ → Matrix n n R) :
    (detLinearCombination A).map f = detLinearCombination (fun i ↦ (A i).map f) := by
  rw [MvPolynomial.map_eq_eval₂Hom_C_comp]
  change eval₂ (C.comp f) X (detLinearCombination A) = _
  rw [eval₂_detLinearCombination, detLinearCombination_def]
  simp only [Matrix.map_map, RingHom.coe_comp]

/-- The determinant test at an arbitrary algebra point. -/
theorem exists_isUnit_span_iff (f : R →+* S) (A : σ → Matrix n n R) :
    (∃ G ∈ Submodule.span S (Set.range fun i ↦ (A i).map f), IsUnit G) ↔
      ∃ v, IsUnit (eval₂ f v (detLinearCombination A)) := by
  rw [← Fintype.range_linearCombination]
  simp only [LinearMap.mem_range, ← Set.mem_range, Set.exists_range_iff,
    Fintype.linearCombination_apply,
    eval₂_detLinearCombination, ← isUnit_iff_isUnit_det]

/-- At geometric points the open tests for an actual invertible element in the span. -/
theorem ker_mem_unitLocus_detLinearCombination_iff {K : Type*} [Field K] [Infinite K]
    (f : R →+* K) (A : σ → Matrix n n R) :
    (⟨RingHom.ker f, RingHom.ker_isPrime f⟩ : PrimeSpectrum R) ∈
      unitLocus (detLinearCombination A) ↔
      ∃ G ∈ Submodule.span K (Set.range fun i ↦ (A i).map f), IsUnit G := by
  rw [ker_mem_unitLocus_iff_exists, exists_isUnit_span_iff]

/-- An invertible combination over any faithfully flat extension forces
the determinant open to cover the base. -/
theorem unitLocus_detLinearCombination_eq_univ [Algebra R S] [Module.FaithfullyFlat R S]
    {A : σ → Matrix n n R}
    (h : ∃ G ∈ Submodule.span S (Set.range fun i ↦ (A i).map (algebraMap R S)), IsUnit G) :
    unitLocus (detLinearCombination A) = Set.univ := by
  obtain ⟨v, hv⟩ := (exists_isUnit_span_iff _ _).mp h
  exact unitLocus_eq_univ_of_isUnit (p := detLinearCombination A) (v := v) hv

end Matrix
