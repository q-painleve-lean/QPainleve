/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Weighted determinant estimates for Laurent matrices

A lower bound on each entry obtained by adding row and column weights
gives a determinant bound by rounding their sum only once.
-/

public section

open scoped LaurentSeries
open Finset

namespace TauCeti.LaurentSeries

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Row and column weights give an integral bound for the determinant.
Rounding after summation retains the contribution of fractional slopes. -/
theorem det_mem_lattice_of_weights (A : Matrix ι ι R⸨X⸩) (u v : ι → ℚ)
    (h : ∀ i j, A i j ∈ lattice R R ⌈u i + v j⌉) :
    A.det ∈ lattice R R ⌈∑ i, u i + ∑ j, v j⌉ := by
  rw [Matrix.det_apply, ← sum_add_distrib]
  apply Submodule.sum_mem
  intro σ _
  rw [Units.smul_def]
  apply Submodule.smul_of_tower_mem
  have hb (s : Finset ι) :
      ∏ j ∈ s, A (σ j) j ∈ lattice R R (∑ j ∈ s, ⌈u (σ j) + v j⌉) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty, prod_empty, mem_lattice_iff]
      intro k hk
      rw [HahnSeries.coeff_one, ite_eq_right hk.ne]
    | @insert j s hj ih =>
      rw [prod_insert hj, sum_insert hj]
      exact mul_mem_lattice (h _ _) ih
  apply lattice_antitone _ (hb univ)
  rw [sum_add_distrib, ← Equiv.sum_comp σ u, ← sum_add_distrib, Int.ceil_le, Int.cast_sum]
  exact sum_le_sum fun i _ ↦ Int.le_ceil _


end TauCeti.LaurentSeries
