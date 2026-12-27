/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Cyclic.Block
public import QPainleve.RingTheory.LaurentSeries.Cyclic.Length
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# Extra coefficients of a shifted cyclic matrix lattice

A cyclic matrix shift moves the cutoff by the slope gap. The quotient of the sum
of the source and shifted lattices by the source records exactly the Laurent
coefficients between the lower cutoff and the source cutoff. Its basis length
is the negative part of the signed determinant computed in `Cyclic.Length`.
-/

public noncomputable section

open Submodule

namespace TauCeti.LaurentSeries

variable {m n : ℕ} [NeZero m] [NeZero n]
variable {S : Type*} [CommRing S] (a b : ℤ) (u : ZMod m → Sˣ) (v : ZMod n → Sˣ) (q : Sˣ) (c : ℚ)

/-- The extra modes in the differential target `D + T(D)` form a free module
with one generator per unit of negative cross product. -/
def cyclicMatrixShiftExcessEquiv :
    let D := cyclicMatrixLattice S S m n c
    (D ⊔ D.map (cyclicMatrixShift a b u v q).toLinearMap).Subquotient D ≃ₗ[S]
      (Fin (b * m - a * n).toNat → S) :=
  (subquotientEquivOfEq _ _ _ _ rfl (sup_map_cyclicMatrixShift a b u v q c)).trans <|
    cyclicMatrixLatticeExcessEquiv S S m n a b c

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
  simpa only [cyclicMatrixShiftExcessEquiv, LinearEquiv.trans_apply,
    subquotientEquivOfEq_mk] using
    cyclicMatrixLatticeExcessEquiv_mk S S a b c
      ⟨Y.val, (sup_map_cyclicMatrixShift a b u v q c) ▸ Y.property⟩ p k

/-- Assembling the vector of all extra Laurent coefficients recovers the
original matrix class. -/
@[simp] theorem cyclicMatrixShiftExcessEquiv_symm_apply
    (Y : let D := cyclicMatrixLattice S S m n c
         ↥(D ⊔ D.map (cyclicMatrixShift a b u v q).toLinearMap)) :
    (cyclicMatrixShiftExcessEquiv a b u v q c).symm
      (fun i ↦
        let z := (Fintype.equivFinOfCardEq (card_cyclicMatrixShiftExcessWindow m n a b c)).symm i
        (Y.val z.1.1 z.1.2).coeff z.2) = Submodule.Quotient.mk Y := by
  have h := cyclicMatrixLatticeExcessEquiv_symm_apply S S (m := m) (n := n) a b c
    ⟨Y.val, (sup_map_cyclicMatrixShift a b u v q c) ▸ Y.property⟩
  rw [cyclicMatrixShiftExcessEquiv, LinearEquiv.symm_trans_apply, h,
    subquotientEquivOfEq_symm_mk]

end TauCeti.LaurentSeries
