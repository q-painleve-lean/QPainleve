/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Cyclic.Block
public import QPainleve.RingTheory.LaurentSeries.WeightedLattice.Index
import QPainleve.RingTheory.LaurentSeries.Cyclic.Length
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# Index and extra coefficients of a shifted cyclic matrix lattice

A cyclic matrix shift moves the cutoff by the slope gap. The quotient of the sum
of the source and shifted lattices by the source records exactly the Laurent
coefficients between the lower cutoff and the source cutoff. Its basis length
is the negative part of the signed determinant computed in `Cyclic.Length`.
-/

public noncomputable section

open Finset Submodule

namespace TauCeti.LaurentSeries

/-- Signed index of a cyclic block shift, valid for any rational cutoff and
any translation on each side, including translations with several cycles. -/
theorem lengthIndex_cyclicMatrixLattice (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]
    (m n : ℕ) [NeZero m] [NeZero n] (a b : ℤ) (c : ℚ) :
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
theorem card_cyclicMatrixShiftExcessWindow (m n : ℕ) [NeZero m] [NeZero n] (a b : ℤ) (c : ℚ) :
    Fintype.card (cyclicMatrixShiftExcessWindow m n a b c) = (b * m - a * n).toNat := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe, Int.card_Ico]
  -- Count in reverse, from the transported cutoff back to c, with rank-one coefficients.
  have h := finrank_cyclicMatrixLatticeQuotient_shift ℚ ℚ m n (-a) (-b)
    (c + ((a : ℚ) / m - (b : ℚ) / n))
  rw [finrank_cyclicMatrixLatticeQuotient, Module.finrank_self, mul_one, mul_one,
    show c + ((a : ℚ) / m - (b : ℚ) / n) + ((↑(-a) : ℚ) / m - (↑(-b) : ℚ) / n) = c by
      push_cast; ring,
    neg_mul, neg_mul, neg_sub_neg] at h
  rw [← h]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [add_min, add_zero, ← min_sub_sub_right, Int.ceil_mono.map_min]
  omega

variable {m n : ℕ} [NeZero m] [NeZero n]
variable {S : Type*} [CommRing S] (a b : ℤ) (u : ZMod m → Sˣ) (v : ZMod n → Sˣ) (q : Sˣ) (c : ℚ)

/-- The extra modes in the differential target `D + T(D)` form a free module
with one generator per unit of negative cross product. -/
def cyclicMatrixShiftExcessEquiv :
    let D := cyclicMatrixLattice S S m n c
    (D ⊔ D.map (cyclicMatrixShift a b u v q).toLinearMap).Subquotient D ≃ₗ[S]
      (Fin (b * m - a * n).toNat → S) :=
  (subquotientEquivOfEq _ _ _ _ rfl (sup_map_cyclicMatrixShift a b u v q c)).trans <|
    (cyclicMatrixLatticeQuotientEquiv S S m n _ c).trans <|
      (LinearEquiv.piCongrRight fun _ ↦ latticeQuotientEquiv S S _ _).trans <|
        (LinearEquiv.piCurry S (fun _ (_ : Finset.Ico _ _) ↦ S)).symm.trans <|
          LinearEquiv.funCongrLeft S S (Fintype.equivFinOfCardEq
            (card_cyclicMatrixShiftExcessWindow m n a b c)).symm

/-- Each slot of the excess equivalence reads its corresponding Laurent coefficient. -/
@[simp] theorem cyclicMatrixShiftExcessEquiv_mk
    (Y : let D := cyclicMatrixLattice S S m n c
         ↥(D ⊔ D.map (cyclicMatrixShift a b u v q).toLinearMap))
    (p : ZMod m × ZMod n)
    (k : Finset.Ico ⌈c + min 0 ((a : ℚ) / m - (b : ℚ) / n) - cyclicWeight m n p⌉
      ⌈c - cyclicWeight m n p⌉) :
    cyclicMatrixShiftExcessEquiv a b u v q c (Submodule.Quotient.mk Y)
      (Fintype.equivFinOfCardEq (card_cyclicMatrixShiftExcessWindow m n a b c) ⟨p, k⟩) =
        (Y.val p.1 p.2).coeff k := by
  simp only [cyclicMatrixShiftExcessEquiv, LinearEquiv.trans_apply,
    LinearEquiv.funCongrLeft_apply]
  erw [LinearMap.funLeft_apply, Equiv.symm_apply_apply]
  simp [Sigma.uncurry]

end TauCeti.LaurentSeries
