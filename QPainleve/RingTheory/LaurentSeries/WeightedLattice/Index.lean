/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.WeightedLattice
public import TauCeti.Algebra.Module.Lattice.LengthIndex
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Pi

/-!
# Finite coefficient intervals for weighted Laurent series

Between two cutoffs each coordinate contributes the coefficients in its own integer
interval. The signed index keeps track of the difference of the rounded cutoffs, with
no ordering assumption on the two lattices.
-/

public noncomputable section

open HahnSeries Submodule

namespace TauCeti.LaurentSeries

variable {Γ ι : Type*} [Ring Γ] [LinearOrder Γ] [FloorRing Γ]
    (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]
    (u v : ι → Γ) (c d : Γ)

/-- The weighted filtration is the product of ordinary filtrations at the
coordinatewise rounded cutoffs. -/
theorem weightedLattice_eq_pi :
    weightedLattice R V u c = pi Set.univ (fun i ↦ lattice R V ⌈c - u i⌉) := by
  ext x
  simp only [mem_weightedLattice_iff_forall_mem_lattice, mem_pi, Set.mem_univ, forall_true_left]

/-- A subquotient of weighted lattices records exactly the coefficients between
the two shifted cutoffs. The interval is empty in components where the inclusion
runs the other way. -/
def weightedLatticeQuotientEquiv :
    (weightedLattice R V u c).Subquotient (weightedLattice R V v d) ≃ₗ[R]
      ((Σ i, ↥(Finset.Ico ⌈c - u i⌉ ⌈d - v i⌉)) → V) :=
  (Submodule.Subquotient.congr (LinearEquiv.refl R _)
    (by rw [LinearEquiv.refl_toLinearMap, map_id, weightedLattice_eq_pi])
    (by rw [LinearEquiv.refl_toLinearMap, map_id, weightedLattice_eq_pi])).trans <|
  ((Submodule.Subquotient.piEquiv (fun i ↦ lattice R V ⌈c - u i⌉)
    (fun i ↦ lattice R V ⌈d - v i⌉)).trans
    (LinearEquiv.piCongrRight fun i ↦ latticeQuotientEquiv R V ⌈c - u i⌉ ⌈d - v i⌉)).trans
    (LinearEquiv.piCurry R (fun i (_ : Finset.Ico ⌈c - u i⌉ ⌈d - v i⌉) ↦ V)).symm

@[simp]
theorem weightedLatticeQuotientEquiv_mk (x : weightedLattice R V u c) (i : ι)
    (k : Finset.Ico ⌈c - u i⌉ ⌈d - v i⌉) :
    weightedLatticeQuotientEquiv R V u v c d (Submodule.Quotient.mk x) ⟨i, k⟩ =
      (x.val i).coeff k := by
  simp [weightedLatticeQuotientEquiv, Sigma.uncurry]

/-- The inverse comparison reconstructs a class whose specified coefficients
are exactly the supplied data. -/
theorem coeff_eq_of_weightedLatticeQuotientEquiv_symm
    (f : (Σ i, ↥(Finset.Ico ⌈c - u i⌉ ⌈d - v i⌉)) → V)
    (x : weightedLattice R V u c)
    (hx : Submodule.Quotient.mk x = (weightedLatticeQuotientEquiv R V u v c d).symm f)
    (i : ι) (k : Finset.Ico ⌈c - u i⌉ ⌈d - v i⌉) :
    (x.val i).coeff k = f ⟨i, k⟩ := by
  rw [← weightedLatticeQuotientEquiv_mk R V u v c d x i k, hx, LinearEquiv.apply_symm_apply]

/-- Count coefficients over a general ring. Each surviving exponent contributes
a copy of the coefficient module. -/
theorem length_weightedLattice_subquotient [Fintype ι] :
    Module.length R ((weightedLattice R V u c).Subquotient (weightedLattice R V v d)) =
      ((∑ i, (⌈d - v i⌉ - ⌈c - u i⌉).toNat : ℕ) : ℕ∞) * Module.length R V := by
  rw [(weightedLatticeQuotientEquiv R V u v c d).length_eq, Module.length_pi]
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_coe, Int.card_Ico]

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
