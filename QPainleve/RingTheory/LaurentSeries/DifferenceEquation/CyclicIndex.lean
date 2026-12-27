/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.WeightedLattice.Index
public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.CyclicBlock
import TauCeti.Algebra.Order.Floor.BigOperators
import TauCeti.Data.ZMod.FinEquiv

/-!
# Index of a cyclic block window

In a block with residue periods `m` and `n`, changing the threshold by
`a / m - b / n` has signed cost `a*n - b*m` per coefficient. The deviation
of each rounded cutoff from its rational value cancels under translation by
`(a,b)` on the product of the two cycles. No coprimality is needed.
-/

public section

open Finset Submodule

namespace TauCeti.LaurentSeries

private theorem sum_carry (m : ℕ) [NeZero m] (a : ℤ) :
    ∑ i : ZMod m, (a + i.val) / (m : ℤ) = a := by
  rw [ZMod.sum_val_eq_sum_range (fun i ↦ (a + i) / (m : ℤ))]
  simpa using Int.sum_range_add_mul_ediv
    (m := m) (a := 1) (by simp) a

/-- Summing the change of rounded cutoff over a rectangular block gives the
signed cross product of its two slope vectors. -/
theorem sum_ceil_sub_cyclicWeight (m n : ℕ) [NeZero m] [NeZero n] (a b : ℤ) (c : ℚ) :
    ∑ p : ZMod m × ZMod n,
      (⌈c + ((a : ℚ) / m - (b : ℚ) / n) - cyclicWeight m n p⌉ - ⌈c - cyclicWeight m n p⌉) =
        a * n - b * m := by
  let e := (Equiv.addRight (a : ZMod m)).prodCongr (Equiv.addRight (b : ZMod n))
  have hs (p : ZMod m × ZMod n) :
      ⌈c + ((a : ℚ) / m - (b : ℚ) / n) - cyclicWeight m n (e p)⌉ =
        ⌈c - cyclicWeight m n p⌉ + ((a + p.1.val) / (m : ℤ) - (b + p.2.val) / (n : ℤ)) := by
    rw [← Int.ceil_add_intCast]
    congr 1
    simp only [e, cyclicWeight_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      Equiv.coe_addRight, Int.cast_sub]
    linarith [ZMod.ediv_add_val_div a p.1, ZMod.ediv_add_val_div b p.2]
  rw [sum_sub_distrib, ← Equiv.sum_comp e (fun p ↦
    ⌈c + ((a : ℚ) / m - (b : ℚ) / n) - cyclicWeight m n p⌉)]
  simp only [hs, sum_add_distrib, add_sub_cancel_left, Fintype.sum_prod_type, sum_sub_distrib,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_sum, sum_carry]
  ring

/-- Count the actual Laurent coefficients retained between the two cyclic block
cutoffs. For a backwards interval the quotient is trivial. -/
theorem card_cyclicWeight_window (m n : ℕ) [NeZero m] [NeZero n] (a b : ℤ) (c : ℚ) :
    Fintype.card (Σ p : ZMod m × ZMod n, ↥(Finset.Ico ⌈c - cyclicWeight m n p⌉
      ⌈c + ((a : ℚ) / m - (b : ℚ) / n) - cyclicWeight m n p⌉)) =
        (a * n - b * m).toNat := by
  rw [← sum_ceil_sub_cyclicWeight m n a b c, Fintype.card_sigma]
  simp only [Fintype.card_coe, Int.card_Ico]
  by_cases h : 0 ≤ (a : ℚ) / m - (b : ℚ) / n
  · have hle (p : ZMod m × ZMod n) :
        0 ≤ ⌈c + ((a : ℚ) / m - (b : ℚ) / n) - cyclicWeight m n p⌉ -
          ⌈c - cyclicWeight m n p⌉ :=
      sub_nonneg.mpr (Int.ceil_le_ceil (by linarith))
    rw [← Int.natCast_inj, Int.toNat_of_nonneg (sum_nonneg fun p _ ↦ hle p), Nat.cast_sum]
    simp only [Int.toNat_of_nonneg, hle]
  · have hle (p : ZMod m × ZMod n) :
        ⌈c + ((a : ℚ) / m - (b : ℚ) / n) - cyclicWeight m n p⌉ - ⌈c - cyclicWeight m n p⌉ ≤ 0 :=
      sub_nonpos.mpr (Int.ceil_le_ceil (by linarith))
    rw [Int.toNat_of_nonpos (sum_nonpos fun p _ ↦ hle p)]
    exact sum_eq_zero fun p _ ↦ Int.toNat_of_nonpos (hle p)

variable (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]

/-- Passing between arrays and matrices preserves both weighted bounds. -/
theorem map_weightedLattice_curryMatrixLinearEquiv (m n : ℕ) (c : ℚ) :
    (weightedLattice R V (cyclicWeight m n) c).map
      (curryMatrixLinearEquiv R (ZMod m) (ZMod n)).toLinearMap =
        cyclicMatrixLattice R V m n c := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext X
  rw [mem_cyclicMatrixLattice_iff_uncurry, mem_comap, LinearEquiv.coe_toLinearMap,
    curryMatrixLinearEquiv_symm_apply]

/-- A shift of a cyclic block leaves one copy of the coefficient module per
unit of positive cross product. The quotient uses the intersection as denominator
so this description also covers a negative shift. -/
noncomputable def cyclicMatrixLatticeQuotientEquiv (m n : ℕ) [NeZero m] [NeZero n]
    (a b : ℤ) (c : ℚ) :
    (cyclicMatrixLattice R V m n c).Subquotient
      (cyclicMatrixLattice R V m n (c + ((a : ℚ) / m - (b : ℚ) / n))) ≃ₗ[R]
        (Fin (a * n - b * m).toNat → V) :=
  let e := curryMatrixLinearEquiv R (V := HahnSeries ℤ V) (ZMod m) (ZMod n)
  (Submodule.Subquotient.congr e (map_weightedLattice_curryMatrixLinearEquiv R V m n c)
    (map_weightedLattice_curryMatrixLinearEquiv R V m n _)).symm.trans <|
    (weightedLatticeQuotientEquiv R V _ _ _ _).trans <|
      LinearEquiv.funCongrLeft R V (Fintype.equivFinOfCardEq
        (card_cyclicWeight_window m n a b c)).symm

/-- Evaluate the block comparison at the slot assigned to a particular matrix
entry and Laurent degree. -/
@[simp]
theorem cyclicMatrixLatticeQuotientEquiv_mk (m n : ℕ) [NeZero m] [NeZero n] (a b : ℤ)
    (c : ℚ) (X : cyclicMatrixLattice R V m n c) (p : ZMod m × ZMod n)
    (k : Finset.Ico ⌈c - cyclicWeight m n p⌉
      ⌈c + ((a : ℚ) / m - (b : ℚ) / n) - cyclicWeight m n p⌉) :
    cyclicMatrixLatticeQuotientEquiv R V m n a b c (Submodule.Quotient.mk X)
      (Fintype.equivFinOfCardEq (card_cyclicWeight_window m n a b c) ⟨p, k⟩) =
        (X.val p.1 p.2).coeff k := by
  simp [cyclicMatrixLatticeQuotientEquiv, Submodule.Subquotient.congr_symm, Function.uncurry]

/-- Signed index of a cyclic block shift, valid for any rational cutoff and
any translation on each side, including translations with several cycles. -/
theorem lengthIndex_cyclicMatrixLattice (m n : ℕ) [NeZero m] [NeZero n] (a b : ℤ) (c : ℚ) :
    (cyclicMatrixLattice R V m n c).lengthIndex
      (cyclicMatrixLattice R V m n (c + ((a : ℚ) / m - (b : ℚ) / n))) =
        (a * n - b * m) * (Module.length R V).toNat := by
  rw [← map_weightedLattice_curryMatrixLinearEquiv, ← map_weightedLattice_curryMatrixLinearEquiv,
    Submodule.lengthIndex_map (LinearEquiv.injective _), lengthIndex_weightedLattice,
    sum_ceil_sub_cyclicWeight]

section Endpoint

variable {S : Type*} [CommRing S] {m n : ℕ} [NeZero m] [NeZero n]
    (a b : ℤ) (u : ZMod m → Sˣ) (v : ZMod n → Sˣ) (q : Sˣ) (c : ℚ)

/-- The image of the high-weight lattice under the matrix transport is the
shifted lattice, as an equality of submodules. -/
theorem map_cyclicMatrixLattice_cyclicMatrixShift :
    (cyclicMatrixLattice S S m n c).map (cyclicMatrixShift a b u v q).toLinearMap =
      cyclicMatrixLattice S S m n (c + ((a : ℚ) / m - (b : ℚ) / n)) := by
  apply SetLike.coe_injective
  exact (bijOn_cyclicMatrixShift a b u v q c).image_eq

/-- The extra modes in the differential target `D + T(D)` form a free module
with one generator per unit of negative cross product. -/
noncomputable def cyclicMatrixShiftExcessEquiv :
    let D := cyclicMatrixLattice S S m n c
    (D ⊔ D.map (cyclicMatrixShift a b u v q).toLinearMap).Subquotient D ≃ₗ[S]
      (Fin (b * m - a * n).toNat → S) := by
  intro D
  dsimp only [D]
  rw [map_cyclicMatrixLattice_cyclicMatrixShift]
  by_cases h : 0 ≤ (a : ℚ) / m - (b : ℚ) / n
  · rw [sup_eq_left.mpr (cyclicMatrixLattice_antitone S (le_add_of_nonneg_right h))]
    have hp : b * m - a * n ≤ (0 : ℤ) := by
      have hm : (0 : ℚ) < m := Nat.cast_pos.mpr (NeZero.pos _)
      have hn : (0 : ℚ) < n := Nat.cast_pos.mpr (NeZero.pos _)
      have he := (div_le_div_iff₀ hn hm).mp (sub_nonneg.mp h)
      exact sub_nonpos.mpr (by exact_mod_cast he)
    rw [Int.toNat_of_nonpos hp]
    have e := cyclicMatrixLatticeQuotientEquiv S S m n 0 0 c
    rw [Int.cast_zero, zero_div, zero_div, sub_self, add_zero, zero_mul, zero_mul, sub_self,
      Int.toNat_zero] at e
    exact e
  · rw [sup_eq_right.mpr
       (cyclicMatrixLattice_antitone S (add_le_of_nonpos_right (le_of_not_ge h)))]
    have he := cyclicMatrixLatticeQuotientEquiv S S m n (-a) (-b)
      (c + ((a : ℚ) / m - (b : ℚ) / n))
    rw [show -a * n - -b * m = b * m - a * n by ring,
      show c + ((a : ℚ) / m - (b : ℚ) / n) + ((↑(-a) : ℚ) / m - (↑(-b) : ℚ) / n) = c by
        push_cast
        ring] at he
    exact he

end Endpoint

end TauCeti.LaurentSeries
