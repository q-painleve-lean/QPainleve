/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.CyclicBlock
import all TauCeti.RingTheory.LaurentSeries.DifferenceEquation.CyclicBlock
import all TauCeti.RingTheory.LaurentSeries.WeightedLattice
import TauCeti.Algebra.BigOperators.Ring.Int
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Dimension.Pi
import QPainleve.LinearAlgebra.Quotient.Pi
import QPainleve.Data.ZMod.IntCast

/-!
# Length of a shifted cyclic matrix filtration

The residue shift permutes the entries. After this permutation each change of
cutoff is an integral carry. Their sum gives the determinant of the two rank
and shift vectors, for every starting cutoff.
-/

public noncomputable section

open scoped LaurentSeries
open TauCeti Finset Module

namespace TauCeti.LaurentSeries

variable (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]
  {m n : ℕ}

/-- The subquotient of the cyclic matrix filtration between cutoffs `c` and `d`.
It vanishes if `d ≤ c`. -/
abbrev cyclicMatrixLatticeQuotient (m n : ℕ) (c d : ℚ) :=
  cyclicMatrixLattice R V m n c ⧸
    (cyclicMatrixLattice R V m n d).comap (cyclicMatrixLattice R V m n c).subtype

/-- Finite jets in a cyclic matrix block are independent scalar jets with
cutoffs shifted by the fractional weight of each entry. -/
def cyclicMatrixLatticeQuotientEquiv (m n : ℕ) (c d : ℚ) :
    cyclicMatrixLatticeQuotient R V m n c d ≃ₗ[R]
      ∀ p : ZMod m × ZMod n, latticeQuotient R V
        ⌈c - cyclicWeight m n p⌉ ⌈d - cyclicWeight m n p⌉ := by
  let f := (curryMatrixLinearEquiv R (V := HahnSeries ℤ V) (ZMod m) (ZMod n)).symm
  let u (p : ZMod m × ZMod n) := lattice R V ⌈c - cyclicWeight m n p⌉
  let e := (f.ofSubmodule' (Submodule.pi Set.univ u)).trans (Submodule.piEquiv u)
  let v (p : ZMod m × ZMod n) := (lattice R V ⌈d - cyclicWeight m n p⌉).comap (u p).subtype
  refine (Submodule.Quotient.equiv _ (Submodule.pi Set.univ v) e ?_).trans
    (Submodule.quotientPiEquiv v)
  change Submodule.map e.toLinearMap ((cyclicMatrixLattice R V m n d).comap
    ((Submodule.pi Set.univ u).comap f.toLinearMap).subtype) = Submodule.pi Set.univ v
  rw [Submodule.map_equiv_eq_comap_symm]
  ext x
  simp only [Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, forall_true_left,
    LinearEquiv.coe_toLinearMap, Submodule.subtype_apply, mem_cyclicMatrixLattice_iff_uncurry,
    mem_weightedLattice_iff_forall_mem_lattice]
  simp only [e, f, LinearEquiv.symm_trans_apply, LinearEquiv.ofSubmodule'_symm_apply,
    LinearEquiv.symm_symm, curryMatrixLinearEquiv_apply, Submodule.coe_piEquiv_symm_apply,
    Function.uncurry, v, Submodule.mem_comap]
  rfl

/-- On representatives the equivalence takes the indicated matrix entry. -/
@[simp] theorem cyclicMatrixLatticeQuotientEquiv_mk (c d : ℚ)
    (x : cyclicMatrixLattice R V m n c) (p : ZMod m × ZMod n) :
    cyclicMatrixLatticeQuotientEquiv R V m n c d (Submodule.Quotient.mk x) p =
      Submodule.Quotient.mk
        (⟨x.val p.1 p.2, ((mem_weightedLattice_iff_forall_mem_lattice ..).mp
          ((mem_cyclicMatrixLattice_iff_uncurry R c _).mp x.property)) p⟩ :
            lattice R V ⌈c - cyclicWeight m n p⌉) := by
  let f := (curryMatrixLinearEquiv R (V := HahnSeries ℤ V) (ZMod m) (ZMod n)).symm
  let u (p : ZMod m × ZMod n) := lattice R V ⌈c - cyclicWeight m n p⌉
  let v (p : ZMod m × ZMod n) := (lattice R V ⌈d - cyclicWeight m n p⌉).comap (u p).subtype
  let y : (Submodule.pi Set.univ u).comap f.toLinearMap := x
  change Submodule.quotientPiEquiv v (Submodule.Quotient.mk
    (((f.ofSubmodule' (Submodule.pi Set.univ u)).trans (Submodule.piEquiv u)) y)) p = _
  rw [Submodule.quotientPiEquiv_mk]
  congr 1
  apply Subtype.ext
  rw [LinearEquiv.trans_apply, Submodule.coe_piEquiv_apply, LinearEquiv.ofSubmodule'_apply]
  simp [f, Function.uncurry, y]

variable [NeZero m] [NeZero n]

instance [Module.Free R V] (c d : ℚ) :
    Module.Free R (cyclicMatrixLatticeQuotient R V m n c d) :=
  .of_equiv (cyclicMatrixLatticeQuotientEquiv R V m n c d).symm

instance [Module.Finite R V] (c d : ℚ) :
    Module.Finite R (cyclicMatrixLatticeQuotient R V m n c d) :=
  .equiv (cyclicMatrixLatticeQuotientEquiv R V m n c d).symm

/-- The total change of the integral coefficient cutoffs under a simultaneous
cyclic shift is independent of the initial level. -/
theorem sum_ceil_sub_cyclicWeight_shift (a b : ℤ) (c : ℚ) :
    (∑ p : ZMod m × ZMod n,
      (⌈c + ((a : ℚ) / m - (b : ℚ) / n) - cyclicWeight m n p⌉ -
        ⌈c - cyclicWeight m n p⌉)) = a * n - b * m := by
  rw [sum_sub_distrib]
  let e := (Equiv.addRight (a : ZMod m)).prodCongr (Equiv.addRight (b : ZMod n))
  have hc (p : ZMod m × ZMod n) :
      ⌈c + ((a : ℚ) / m - (b : ℚ) / n) - cyclicWeight m n (e p)⌉ =
        ⌈c - cyclicWeight m n p⌉ + ((a + p.1.val) / (m : ℤ) - (b + p.2.val) / (n : ℤ)) := by
    rw [← Int.ceil_add_intCast]
    congr 1
    simp only [e, cyclicWeight_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      Equiv.coe_addRight, Int.cast_sub]
    linarith only [ZMod.ediv_add_val_div a p.1, ZMod.ediv_add_val_div b p.2]
  rw [← Equiv.sum_comp e (fun p ↦ ⌈c + ((a : ℚ) / m - (b : ℚ) / n) - cyclicWeight m n p⌉)]
  simp only [hc, sum_add_distrib, add_sub_cancel_left, Fintype.sum_prod_type, sum_sub_distrib,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_sum, ZMod.sum_add_val_ediv]
  rw [mul_comm _ a, mul_comm _ b]

/-- For arbitrary cuts the rank is the sum of the lengths of the independent
entry intervals, with the coefficient module as multiplicity. -/
theorem finrank_cyclicMatrixLatticeQuotient [StrongRankCondition R]
    [Module.Free R V] (m n : ℕ) [NeZero m] [NeZero n] (c d : ℚ) :
    finrank R (cyclicMatrixLatticeQuotient R V m n c d) =
      (∑ p : ZMod m × ZMod n,
        (⌈d - cyclicWeight m n p⌉ - ⌈c - cyclicWeight m n p⌉).toNat) * finrank R V := by
  let f := LinearEquiv.piCongrRight fun p : ZMod m × ZMod n ↦
    latticeQuotientEquiv R V ⌈c - cyclicWeight m n p⌉ ⌈d - cyclicWeight m n p⌉
  let g := LinearEquiv.piCurry R (fun (p : ZMod m × ZMod n)
    (_ : Finset.Ico ⌈c - cyclicWeight m n p⌉ ⌈d - cyclicWeight m n p⌉) ↦ V)
  rw [(cyclicMatrixLatticeQuotientEquiv R V m n c d).finrank_eq, f.finrank_eq, ← g.finrank_eq,
    finrank_fun_eq_nat_card_mul, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_coe, Int.card_Ico]

/-- The positive part of the signed determinant counts the coefficients lost
under a cyclic block shift. The initial rational cutoff is arbitrary. -/
theorem finrank_cyclicMatrixLatticeQuotient_shift [StrongRankCondition R]
    [Module.Free R V] (m n : ℕ) [NeZero m] [NeZero n] (a b : ℤ) (c : ℚ) :
    finrank R (cyclicMatrixLatticeQuotient R V m n c (c + ((a : ℚ) / m - (b : ℚ) / n))) =
      (a * n - b * m).toNat * finrank R V := by
  rw [finrank_cyclicMatrixLatticeQuotient]
  congr 1
  rw [← sum_ceil_sub_cyclicWeight_shift (m := m) (n := n) a b c]
  by_cases h : 0 ≤ (a : ℚ) / m - (b : ℚ) / n
  · have hh (p : ZMod m × ZMod n) :
        0 ≤ ⌈c + ((a : ℚ) / m - (b : ℚ) / n) - cyclicWeight m n p⌉ -
          ⌈c - cyclicWeight m n p⌉ :=
      sub_nonneg.mpr (Int.ceil_mono (sub_le_sub_right (le_add_of_nonneg_right h) _))
    exact Int.toNat_sum_of_nonneg (fun p _ ↦ hh p) |>.symm
  · have hh (p : ZMod m × ZMod n) :
        ⌈c + ((a : ℚ) / m - (b : ℚ) / n) - cyclicWeight m n p⌉ -
          ⌈c - cyclicWeight m n p⌉ ≤ 0 :=
      sub_nonpos.mpr (Int.ceil_mono (sub_le_sub_right (add_le_of_nonpos_right (le_of_not_ge h)) _))
    rw [Int.toNat_of_nonpos (sum_nonpos fun p _ ↦ hh p)]
    exact sum_eq_zero fun p _ ↦ Int.toNat_of_nonpos (hh p)

/-- The two directions of a pair of blocks contribute the absolute determinant.
For scalar coefficients this counts the local length of the unordered pair. -/
theorem finrank_cyclicMatrixLatticeQuotient_add_reverse [StrongRankCondition R]
    [Module.Free R V] (m n : ℕ) [NeZero m] [NeZero n] (a b : ℤ) (c d : ℚ) :
    finrank R (cyclicMatrixLatticeQuotient R V m n c (c + ((a : ℚ) / m - (b : ℚ) / n))) +
      finrank R (cyclicMatrixLatticeQuotient R V n m d (d + ((b : ℚ) / n - (a : ℚ) / m))) =
        (a * n - b * m).natAbs * finrank R V := by
  rw [finrank_cyclicMatrixLatticeQuotient_shift, finrank_cyclicMatrixLatticeQuotient_shift,
    ← add_mul, ← neg_sub (a * n) (b * m), Int.toNat_add_toNat_neg_eq_natAbs]

end TauCeti.LaurentSeries
