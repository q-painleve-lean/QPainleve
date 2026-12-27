/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
public import TauCeti.LinearAlgebra.Matrix.EntryFiltration
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Weighted determinant estimates for Laurent matrices

A lower bound for each permutation weight gives a determinant bound by
rounding only after summation. Separable weights use the entry filtration.
-/

public section

open scoped LaurentSeries
open Finset HahnSeries Matrix

namespace TauCeti.LaurentSeries

private def rationalLattice (R : Type*) [CommRing R] (q : ℚ) : AddSubgroup R⸨X⸩ :=
  (lattice R R ⌈q⌉).toAddSubgroup

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

private instance : SetLike.GradedMonoid (rationalLattice R) where
  one_mem := by
    change (1 : R⸨X⸩) ∈ lattice R R ⌈(0 : ℚ)⌉
    simpa using coe_powerSeries_mem_lattice_zero (1 : PowerSeries R)
  mul_mem := fun {i j _ _} hx hy ↦
    lattice_antitone (Int.ceil_add_le i j) (mul_mem_lattice hx hy)

/-- If every matching of rows to columns has total weight at least `L`, the
determinant has Laurent order at least `⌈L⌉`. -/
theorem det_mem_lattice_of_permutation_bound (A : Matrix ι ι R⸨X⸩) (c : ι → ι → ℚ)
    {L : ℚ} (h : ∀ i j, A i j ∈ lattice R R ⌈c i j⌉)
    (hL : ∀ σ : Equiv.Perm ι, L ≤ ∑ j, c (σ j) j) : A.det ∈ lattice R R ⌈L⌉ := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ ↦ ?_
  rw [Units.smul_def]
  apply Submodule.smul_of_tower_mem
  apply lattice_antitone (Int.ceil_mono (hL σ))
  exact SetLike.prod_mem_graded (rationalLattice R) (fun j ↦ c (σ j) j)
    (fun j ↦ A (σ j) j) fun j _ ↦ h (σ j) j

/-- Row and column weights give an integral bound for the determinant.
Rounding after summation retains the contribution of fractional slopes. -/
theorem det_mem_lattice_of_weights (A : Matrix ι ι R⸨X⸩) (u v : ι → ℚ)
    (h : ∀ i j, A i j ∈ lattice R R ⌈u i + v j⌉) :
    A.det ∈ lattice R R ⌈∑ i, u i + ∑ j, v j⌉ := by
  have he : A ∈ Matrix.entryFiltration (rationalLattice R) u (-v) 0 := by
    rw [Matrix.mem_entryFiltration_iff]
    intro i j
    rw [zero_add, Pi.neg_apply, sub_neg_eq_add]
    exact h i j
  simpa only [smul_zero, zero_add, Pi.neg_apply, sum_neg_distrib, sub_neg_eq_add]
    using! Matrix.det_mem_of_mem_entryFiltration he

/-- A Laurent matrix with integral entries has integral determinant. -/
theorem det_mem_lattice_zero {A : Matrix ι ι R⸨X⸩} (h : ∀ i j, A i j ∈ lattice R R 0) :
    A.det ∈ lattice R R 0 := by
  simpa using det_mem_lattice_of_weights A (fun _ ↦ 0) (fun _ ↦ 0)
    (fun i j ↦ by simpa using h i j)

/-- A constant invertible row operation on each coefficient vector preserves
every lower bound on the Laurent order of the determinant. -/
theorem exists_matrix_of_coeff_change
    (A : Matrix ι ι R⸨X⸩) (E : (ι → R) ≃ₗ[R] (ι → R)) :
    ∃ B : Matrix ι ι R⸨X⸩, (∀ i j k, (B i j).coeff k = E (fun l ↦ (A l j).coeff k) i) ∧
      ∀ a, B.det ∈ lattice R R a ↔ A.det ∈ lattice R R a := by
  let P := E.toLinearMap.toMatrix'
  refine ⟨C.mapMatrix P * A, ?_, ?_⟩
  · intro i j k
    rw [← LinearEquiv.coe_toLinearMap, ← LinearMap.toMatrix'_mulVec]
    simp only [P, Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      C_mul_eq_smul, coeff_sum, coeff_smul, smul_eq_mul, Matrix.mulVec_apply, Matrix.row_apply,
      dotProduct]
  · have hu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).mp
      (LinearMap.isUnit_toMatrix'_iff.mpr ((Module.End.isUnit_iff _).mpr E.bijective))
    intro a
    rw [det_mul, ← RingHom.map_det, C_mul_eq_smul]
    exact (lattice R R _).smul_mem_iff_of_isUnit hu

end TauCeti.LaurentSeries
