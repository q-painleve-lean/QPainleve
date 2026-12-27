/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
public import TauCeti.RingTheory.LaurentSeries.Rescale
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Matrix

/-!
# Laurent matrix windows and order bounds
-/

public noncomputable section

open scoped LaurentSeries
open Matrix Submodule

namespace TauCeti.LaurentSeries

variable {m n l : Type*} {a b : ℤ}

/-- A matrix jet has one coordinate for each entry and each degree in [a, b). -/
def matrixJetEquiv (R V m n : Type*) [Ring R] [AddCommGroup V] [Module R V] (a b : ℤ) :
    ((lattice R V a).matrix (m := m) (n := n)).Subquotient (lattice R V b).matrix ≃ₗ[R]
      (m → n → Finset.Ico a b → V) :=
  (Subquotient.matrixEquiv m n _ _).trans (LinearEquiv.piCongrRight fun _ ↦
    LinearEquiv.piCongrRight fun _ ↦ latticeQuotientEquiv R V a b)

theorem matrixJetEquiv_mk {S V : Type*} [Ring S] [AddCommGroup V] [Module S V] (a b : ℤ)
    (X : (lattice S V a).matrix (m := m) (n := n)) (i : m) (j : n) (k : Finset.Ico a b) :
    matrixJetEquiv S V m n a b (Submodule.Quotient.mk X) i j k = (X.val i j).coeff k := by
  simp only [matrixJetEquiv, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply]
  erw [Subquotient.matrixEquiv_mk, latticeQuotientEquiv_mk]

/-- Multiplication adds the entrywise lower bounds on Laurent degrees. -/
theorem mul_mem_matrix_lattice {R : Type*} [Semiring R]
    [Fintype n] {X : Matrix m n R⸨X⸩} {Y : Matrix n l R⸨X⸩}
    (hx : X ∈ (lattice R R a).matrix) (hy : Y ∈ (lattice R R b).matrix) :
    X * Y ∈ (lattice R R (a + b)).matrix := by
  intro i j
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ fun k _ ↦ mul_mem_lattice (hx i k) (hy k j)

/-- Dilation preserves each entrywise order condition. -/
theorem map_rescale_mem_matrix_lattice_iff {R : Type*} [CommSemiring R]
    (q : Rˣ) (X : Matrix m n R⸨X⸩) :
    X.map (rescale q) ∈ (lattice R R a).matrix ↔ X ∈ (lattice R R a).matrix := by
  change (∀ i j, rescale q (X i j) ∈ lattice R R a) ↔ ∀ i j, X i j ∈ lattice R R a
  simp only [mem_lattice_iff_le_orderTop, orderTop_rescale]

end TauCeti.LaurentSeries
