/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
public import TauCeti.RingTheory.LaurentSeries.Rescale
import QPainleve.RingTheory.LaurentSeries.WeightedLattice.Basic

/-!
# Laurent matrix lattice bounds
-/

public noncomputable section

open scoped LaurentSeries
open Matrix Submodule

namespace TauCeti.LaurentSeries

variable {m n l : Type*} {a b : ℤ}

private theorem zeroWeight_iff {R : Type*} [Semiring R]
    {ι κ : Type*} (Z : Matrix ι κ R⸨X⸩) (c : ℤ) :
    Z ∈ weightedMatrixLattice R R (fun _ ↦ 0) c ↔
      Z ∈ (lattice R R c).matrix := by
  simp only [mem_weightedMatrixLattice_iff_forall_mem_lattice, sub_zero]
  rfl

/-- Multiplication adds the entrywise lower bounds on Laurent degrees. -/
theorem mul_mem_matrix_lattice {R : Type*} [Semiring R]
    [Fintype n] {X : Matrix m n R⸨X⸩} {Y : Matrix n l R⸨X⸩}
    (hx : X ∈ (lattice R R a).matrix) (hy : Y ∈ (lattice R R b).matrix) :
    X * Y ∈ (lattice R R (a + b)).matrix := by
  rw [← zeroWeight_iff] at hx hy ⊢
  exact mul_mem_weightedMatrixLattice hx hy fun _ _ _ ↦ by simp

/-- Dilation preserves each entrywise order condition. -/
@[simp] theorem map_rescale_mem_matrix_lattice_iff {R : Type*} [CommSemiring R]
    (q : Rˣ) (X : Matrix m n R⸨X⸩) :
    X.map (rescale q) ∈ (lattice R R a).matrix ↔ X ∈ (lattice R R a).matrix := by
  change (∀ i j, rescale q (X i j) ∈ lattice R R a) ↔ ∀ i j, X i j ∈ lattice R R a
  simp only [mem_lattice_iff_le_orderTop, orderTop_rescale]

end TauCeti.LaurentSeries
