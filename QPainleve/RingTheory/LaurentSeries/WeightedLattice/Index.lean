/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.WeightedLattice
public import TauCeti.Algebra.Module.Lattice.LengthIndex

/-!
# Finite coefficient intervals for weighted Laurent series

Between two cutoffs each coordinate contributes the coefficients in its own integer
interval. The signed index keeps track of the difference of the rounded cutoffs, with
no ordering assumption on the two lattices.
-/

public section

open Submodule

namespace TauCeti.LaurentSeries

variable {Γ ι : Type*} [Ring Γ] [LinearOrder Γ] [FloorRing Γ]
    (u v : ι → Γ) (c d : Γ)

variable (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V] in
/-- The weighted filtration is the product of ordinary filtrations at the
coordinatewise rounded cutoffs. -/
theorem weightedLattice_eq_pi :
    weightedLattice R V u c = pi Set.univ (fun i ↦ lattice R V ⌈c - u i⌉) := by
  ext x
  simp only [mem_weightedLattice_iff_forall_mem_lattice, mem_pi, Set.mem_univ, forall_true_left]

variable (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]

/-- Count coefficients over a general ring. Each surviving exponent contributes
a copy of the coefficient module. -/
theorem length_weightedLattice_subquotient [Fintype ι] :
    Module.length R ((weightedLattice R V u c).Subquotient (weightedLattice R V v d)) =
      ((∑ i, (⌈d - v i⌉ - ⌈c - u i⌉).toNat : ℕ) : ℕ∞) * Module.length R V := by
  rw [weightedLattice_eq_pi, weightedLattice_eq_pi,
    (Subquotient.piEquiv _ _).length_eq, Module.length_pi_of_fintype]
  simp only [(latticeQuotientEquiv R V _ _).length_eq, Module.length_pi,
    ENat.card_eq_coe_fintype_card, Fintype.card_coe, Int.card_Ico, Finset.sum_mul, Nat.cast_sum]

/-- Signed index of two weighted lattices. The two sets of weights may differ.
The coefficient length is read with the convention of `Submodule.lengthIndex`. -/
theorem lengthIndex_weightedLattice [Fintype ι] :
    (weightedLattice R V u c).lengthIndex (weightedLattice R V v d) =
      (∑ i, (⌈d - v i⌉ - ⌈c - u i⌉)) * (Module.length R V).toNat := by
  rw [lengthIndex_def, length_weightedLattice_subquotient,
    length_weightedLattice_subquotient]
  simp only [ENat.toNat_mul, ENat.toNat_natCast]
  simp only [Nat.cast_mul, Nat.cast_sum,
    ← sub_mul, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  omega

end TauCeti.LaurentSeries
