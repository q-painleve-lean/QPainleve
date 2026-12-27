/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.CyclicBlock
import all TauCeti.RingTheory.LaurentSeries.DifferenceEquation.CyclicBlock
public import QPainleve.RingTheory.LaurentSeries.WeightedLattice.Index
import TauCeti.Algebra.BigOperators.Ring.Int
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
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
  (cyclicMatrixLattice R V m n c).Subquotient (cyclicMatrixLattice R V m n d)

/-- Uncurrying transports a matrix subquotient to its weighted array subquotient. -/
def cyclicMatrixLatticeQuotientUncurry (m n : ℕ) (c d : ℚ) :
    cyclicMatrixLatticeQuotient R V m n c d ≃ₗ[R]
      weightedLatticeQuotient R V (cyclicWeight m n) c d := by
  let f := (curryMatrixLinearEquiv R (V := HahnSeries ℤ V) (ZMod m) (ZMod n)).symm
  exact f.toLinearMap.comapSubquotientEquivOfSurjective f.surjective
    (weightedLattice R V (cyclicWeight m n) d) (weightedLattice R V (cyclicWeight m n) c)

/-- On representatives this transport uncurries the underlying matrix. -/
@[simp] theorem cyclicMatrixLatticeQuotientUncurry_mk (c d : ℚ)
    (x : cyclicMatrixLattice R V m n c) :
    cyclicMatrixLatticeQuotientUncurry R V m n c d (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        (⟨Function.uncurry x.val, (mem_cyclicMatrixLattice_iff_uncurry R c _).mp x.property⟩ :
          weightedLattice R V (cyclicWeight m n) c) := by
  unfold cyclicMatrixLatticeQuotientUncurry
  erw [LinearMap.comapSubquotientEquivOfSurjective_apply]
  congr 1
  apply Subtype.ext
  exact curryMatrixLinearEquiv_symm_apply ..

/-- The inverse transport curries an array representative. -/
@[simp] theorem cyclicMatrixLatticeQuotientUncurry_symm_mk (c d : ℚ)
    (y : weightedLattice R V (cyclicWeight m n) c) :
    (cyclicMatrixLatticeQuotientUncurry R V m n c d).symm (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk
        (⟨fun i j ↦ y.val (i, j), (mem_cyclicMatrixLattice_iff_uncurry R c _).mpr y.property⟩ :
          cyclicMatrixLattice R V m n c) := by
  rw [LinearEquiv.symm_apply_eq, cyclicMatrixLatticeQuotientUncurry_mk]
  rfl

/-- Finite jets in a cyclic matrix block are independent scalar jets with
cutoffs shifted by the fractional weight of each entry. -/
def cyclicMatrixLatticeQuotientEquiv (m n : ℕ) (c d : ℚ) :
    cyclicMatrixLatticeQuotient R V m n c d ≃ₗ[R]
      ∀ p : ZMod m × ZMod n, latticeQuotient R V
        ⌈c - cyclicWeight m n p⌉ ⌈d - cyclicWeight m n p⌉ :=
  (cyclicMatrixLatticeQuotientUncurry R V m n c d).trans
    (weightedLatticeQuotientEquiv R V (cyclicWeight m n) c d)

/-- On representatives the equivalence takes the indicated matrix entry. -/
@[simp↓] theorem cyclicMatrixLatticeQuotientEquiv_mk (c d : ℚ)
    (x : cyclicMatrixLattice R V m n c) (p : ZMod m × ZMod n) :
    cyclicMatrixLatticeQuotientEquiv R V m n c d (Submodule.Quotient.mk x) p =
      Submodule.Quotient.mk
        (⟨x.val p.1 p.2, ((mem_weightedLattice_iff_forall_mem_lattice ..).mp
          ((mem_cyclicMatrixLattice_iff_uncurry R c _).mp x.property)) p⟩ :
            lattice R V ⌈c - cyclicWeight m n p⌉) := by
  simp only [cyclicMatrixLatticeQuotientEquiv, LinearEquiv.trans_apply,
    cyclicMatrixLatticeQuotientUncurry_mk, weightedLatticeQuotientEquiv_mk]
  rfl

/-- Any representatives of the entry jets assemble to the indicated matrix class. -/
@[simp] theorem cyclicMatrixLatticeQuotientEquiv_symm_apply (c d : ℚ)
    (x : ∀ p : ZMod m × ZMod n, lattice R V ⌈c - cyclicWeight m n p⌉) :
    (cyclicMatrixLatticeQuotientEquiv R V m n c d).symm (fun p ↦ Submodule.Quotient.mk (x p)) =
      Submodule.Quotient.mk
        (⟨fun i j ↦ (x (i, j)).val, (mem_cyclicMatrixLattice_iff_uncurry R c _).mpr
          ((mem_weightedLattice_iff_forall_mem_lattice ..).mpr fun p ↦ (x p).property)⟩ :
            cyclicMatrixLattice R V m n c) := by
  rw [LinearEquiv.symm_apply_eq]
  funext p
  rw [cyclicMatrixLatticeQuotientEquiv_mk]

variable [NeZero m] [NeZero n]

instance [Module.Free R V] (c d : ℚ) :
    Module.Free R (cyclicMatrixLatticeQuotient R V m n c d) :=
  .of_equiv (cyclicMatrixLatticeQuotientUncurry R V m n c d).symm

instance [Module.Finite R V] (c d : ℚ) :
    Module.Finite R (cyclicMatrixLatticeQuotient R V m n c d) :=
  .equiv (cyclicMatrixLatticeQuotientUncurry R V m n c d).symm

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
  rw [(cyclicMatrixLatticeQuotientUncurry R V m n c d).finrank_eq, finrank_weightedLatticeQuotient]

/-- The number of coefficient slots lost in a cyclic shift is the positive part
of the signed determinant, independently of the starting cutoff. -/
theorem sum_toNat_ceil_sub_cyclicWeight_shift (a b : ℤ) (c : ℚ) :
    (∑ p : ZMod m × ZMod n,
      (⌈c + ((a : ℚ) / m - (b : ℚ) / n) - cyclicWeight m n p⌉ -
        ⌈c - cyclicWeight m n p⌉).toNat) = (a * n - b * m).toNat := by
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

/-- The positive part of the signed determinant counts the coefficients lost
under a cyclic block shift. The initial rational cutoff is arbitrary. -/
theorem finrank_cyclicMatrixLatticeQuotient_shift [StrongRankCondition R]
    [Module.Free R V] (m n : ℕ) [NeZero m] [NeZero n] (a b : ℤ) (c : ℚ) :
    finrank R (cyclicMatrixLatticeQuotient R V m n c (c + ((a : ℚ) / m - (b : ℚ) / n))) =
      (a * n - b * m).toNat * finrank R V := by
  rw [finrank_cyclicMatrixLatticeQuotient, sum_toNat_ceil_sub_cyclicWeight_shift]

/-- The two directions of a pair of blocks contribute the absolute determinant.
For scalar coefficients this counts the local length of the unordered pair. -/
theorem finrank_cyclicMatrixLatticeQuotient_add_reverse [StrongRankCondition R]
    [Module.Free R V] (m n : ℕ) [NeZero m] [NeZero n] (a b : ℤ) (c d : ℚ) :
    finrank R (cyclicMatrixLatticeQuotient R V m n c (c + ((a : ℚ) / m - (b : ℚ) / n))) +
      finrank R (cyclicMatrixLatticeQuotient R V n m d (d + ((b : ℚ) / n - (a : ℚ) / m))) =
        (a * n - b * m).natAbs * finrank R V := by
  rw [finrank_cyclicMatrixLatticeQuotient_shift, finrank_cyclicMatrixLatticeQuotient_shift,
    ← add_mul, ← neg_sub (a * n) (b * m), Int.toNat_add_toNat_neg_eq_natAbs]

/-- Signed index of a cyclic block shift, valid for any rational cutoff and
any translation on each side, including translations with several cycles. -/
theorem lengthIndex_cyclicMatrixLattice (m n : ℕ) [NeZero m] [NeZero n] (a b : ℤ) (c : ℚ) :
    (cyclicMatrixLattice R V m n c).lengthIndex
      (cyclicMatrixLattice R V m n (c + ((a : ℚ) / m - (b : ℚ) / n))) =
        (a * n - b * m) * (Module.length R V).toNat := by
  rw [Submodule.lengthIndex_def, (cyclicMatrixLatticeQuotientUncurry R V m n _ _).length_eq,
    (cyclicMatrixLatticeQuotientUncurry R V m n _ _).length_eq, ← Submodule.lengthIndex_def,
    lengthIndex_weightedLattice, sum_ceil_sub_cyclicWeight_shift]

/-- Laurent slots of the extra modes of a cyclic matrix shift. A slot identifies
a matrix entry and the actual Laurent exponent in that entry. -/
abbrev cyclicMatrixShiftExcessWindow (m n : ℕ) (a b : ℤ) (c : ℚ) :=
  Σ p : ZMod m × ZMod n,
    ↥(Finset.Ico ⌈c + min 0 ((a : ℚ) / m - (b : ℚ) / n) - cyclicWeight m n p⌉
      ⌈c - cyclicWeight m n p⌉)

/-- The number of extra modes is the negative part of the signed determinant,
including for pairs of periods with a common factor. -/
-- The generic cardinality rule for sigma types would otherwise expand the window first.
@[simp high] theorem card_cyclicMatrixShiftExcessWindow (m n : ℕ) [NeZero m] [NeZero n]
    (a b : ℤ) (c : ℚ) :
    Fintype.card (cyclicMatrixShiftExcessWindow m n a b c) = (b * m - a * n).toNat := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe, Int.card_Ico]
  have h := sum_toNat_ceil_sub_cyclicWeight_shift (m := m) (n := n) (-a) (-b)
    (c + ((a : ℚ) / m - (b : ℚ) / n))
  rw [show c + ((a : ℚ) / m - (b : ℚ) / n) + ((↑(-a) : ℚ) / m - (↑(-b) : ℚ) / n) = c by
      push_cast; ring,
    neg_mul, neg_mul, neg_sub_neg] at h
  rw [← h]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [add_min, add_zero, ← min_sub_sub_right, Int.ceil_mono.map_min]
  omega

/-- For arbitrary coefficient modules, the quotient recording excess modes
has one copy of the module per unit of negative cross product. -/
def cyclicMatrixLatticeExcessEquiv (m n : ℕ) [NeZero m] [NeZero n] (a b : ℤ) (c : ℚ) :
    cyclicMatrixLatticeQuotient R V m n (c + min 0 ((a : ℚ) / m - (b : ℚ) / n)) c ≃ₗ[R]
      (Fin (b * m - a * n).toNat → V) :=
  (cyclicMatrixLatticeQuotientUncurry R V m n _ c).trans <|
    (weightedLatticeCoeffEquiv R V (cyclicWeight m n) (cyclicWeight m n) _ c).trans <|
      LinearEquiv.funCongrLeft R V (Fintype.equivFinOfCardEq
        (card_cyclicMatrixShiftExcessWindow m n a b c)).symm

/-- Each slot reads the indicated matrix coefficient, with values in the full module. -/
@[simp] theorem cyclicMatrixLatticeExcessEquiv_mk (a b : ℤ) (c : ℚ)
    (Y : cyclicMatrixLattice R V m n (c + min 0 ((a : ℚ) / m - (b : ℚ) / n)))
    (p : ZMod m × ZMod n)
    (k : Finset.Ico ⌈c + min 0 ((a : ℚ) / m - (b : ℚ) / n) - cyclicWeight m n p⌉
      ⌈c - cyclicWeight m n p⌉) :
    cyclicMatrixLatticeExcessEquiv R V m n a b c (Submodule.Quotient.mk Y)
      (Fintype.equivFinOfCardEq (card_cyclicMatrixShiftExcessWindow m n a b c) ⟨p, k⟩) =
        (Y.val p.1 p.2).coeff k := by
  simp only [cyclicMatrixLatticeExcessEquiv, LinearEquiv.trans_apply,
    LinearEquiv.funCongrLeft_apply]
  erw [LinearMap.funLeft_apply, Equiv.symm_apply_apply]
  rw [cyclicMatrixLatticeQuotientUncurry_mk, weightedLatticeCoeffEquiv_mk]
  rfl

/-- The full list of coefficient slots reconstructs a matrix class with
arbitrary module coefficients. -/
@[simp] theorem cyclicMatrixLatticeExcessEquiv_symm_apply (a b : ℤ) (c : ℚ)
    (Y : cyclicMatrixLattice R V m n (c + min 0 ((a : ℚ) / m - (b : ℚ) / n))) :
    (cyclicMatrixLatticeExcessEquiv R V m n a b c).symm
      (fun i ↦
        let z := (Fintype.equivFinOfCardEq (card_cyclicMatrixShiftExcessWindow m n a b c)).symm i
        (Y.val z.1.1 z.1.2).coeff z.2) = Submodule.Quotient.mk Y := by
  rw [cyclicMatrixLatticeExcessEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_trans_apply]
  rw [LinearEquiv.symm_apply_eq, cyclicMatrixLatticeQuotientUncurry_mk]
  rw [← weightedLatticeCoeffEquiv_symm_apply, LinearEquiv.funCongrLeft_symm]
  congr 1
  funext z
  rw [LinearEquiv.funCongrLeft_apply]
  erw [LinearMap.funLeft_apply]
  dsimp only [Equiv.symm_symm]
  erw [Equiv.symm_apply_apply]
  rfl

end TauCeti.LaurentSeries
