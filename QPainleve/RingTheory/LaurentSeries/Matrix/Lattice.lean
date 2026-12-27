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
    Function.uncurry Z ∈ weightedLattice R R (fun _ ↦ (0 : ℤ) - 0) c ↔
      Z ∈ (lattice R R c).matrix := by
  simp only [mem_weightedLattice_iff_forall_mem_lattice, sub_zero,
    Prod.forall]
  rfl

/-- Multiplication adds the entrywise lower bounds on Laurent degrees. -/
theorem mul_mem_matrix_lattice {R : Type*} [Semiring R]
    [Fintype n] {X : Matrix m n R⸨X⸩} {Y : Matrix n l R⸨X⸩}
    (hx : X ∈ (lattice R R a).matrix) (hy : Y ∈ (lattice R R b).matrix) :
    X * Y ∈ (lattice R R (a + b)).matrix := by
  exact (zeroWeight_iff _ _).mp (mul_mem_weightedLattice (X := X) (Y := Y) (fun _ ↦ (0 : ℤ))
    (fun _ ↦ 0) (fun _ ↦ 0) ((zeroWeight_iff X a).mpr hx) ((zeroWeight_iff Y b).mpr hy))

/-- Dilation preserves each entrywise order condition. -/
@[simp] theorem map_rescale_mem_matrix_lattice_iff {R : Type*} [CommSemiring R]
    (q : Rˣ) (X : Matrix m n R⸨X⸩) :
    X.map (rescale q) ∈ (lattice R R a).matrix ↔ X ∈ (lattice R R a).matrix := by
  change (∀ i j, rescale q (X i j) ∈ lattice R R a) ↔ ∀ i j, X i j ∈ lattice R R a
  simp only [mem_lattice_iff_le_orderTop, orderTop_rescale]

end TauCeti.LaurentSeries
