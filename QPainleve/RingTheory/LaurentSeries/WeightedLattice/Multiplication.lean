/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.WeightedLattice.Basic
import QPainleve.LinearAlgebra.Submodule.FilteredPerturbation

/-! # Matrix weights from offsets on the index sets -/

public section

open scoped LaurentSeries

namespace TauCeti.LaurentSeries

variable {Γ : Type*} [Ring Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [FloorRing Γ]
    {ι κ μ S : Type*}

/-- When all weights are differences of offsets, the intermediate
offsets cancel and the thresholds add under multiplication. -/
theorem mul_mem_weightedMatrixLattice_sub [Semiring S] [Fintype κ]
    {r : ι → Γ} {s : κ → Γ} {t : μ → Γ} {c d : Γ}
    {X : Matrix ι κ S⸨X⸩} {Y : Matrix κ μ S⸨X⸩}
    (hx : X ∈ weightedMatrixLattice S S (fun p ↦ r p.1 - s p.2) c)
    (hy : Y ∈ weightedMatrixLattice S S (fun p ↦ s p.1 - t p.2) d) :
    X * Y ∈ weightedMatrixLattice S S (fun p ↦ r p.1 - t p.2) (c + d) :=
  mul_mem_weightedMatrixLattice hx hy fun _ _ _ ↦ le_of_eq (by abel)

/-- Any positive weighted correction to the identity is invertible. -/
theorem isUnit_one_add_of_mem_weightedMatrixLattice_sub
    [Archimedean Γ] [Ring S] [Fintype ι] [DecidableEq ι]
    {r : ι → Γ} {c : Γ} (hc : 0 < c) {X : Matrix ι ι S⸨X⸩}
    (hx : X ∈ weightedMatrixLattice S S (fun p ↦ r p.1 - r p.2) c) :
    IsUnit (1 + X) := by
  let w (p : ι × ι) := r p.1 - r p.2
  have hf := isCompleteFiltration_weightedMatrixLattice (R := S) (V := S) hc w c
  have hm (n : ℕ) (Y : Matrix ι ι S⸨X⸩) (hy : Y ∈ weightedMatrixLattice S S w (c + n * c)) :
      X * Y ∈ weightedMatrixLattice S S w (c + ↑(n + 1) * c) := by
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, add_comm _ c]
    exact mul_mem_weightedMatrixLattice_sub hx hy
  refine hf.isUnit_one_add_of_mul_mem (by simpa [w] using hx) hm ?_
  intro y hy
  apply hf.antitone (Nat.zero_le 1)
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at hy ⊢
  exact mul_mem_weightedMatrixLattice_sub hy hx

end TauCeti.LaurentSeries
