/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.CyclicBlock
import TauCeti.LinearAlgebra.Matrix.Determinant.CyclicShift

/-!
# Determinant of a cyclic Laurent matrix
-/

public section

open HahnSeries
open scoped LaurentSeries

namespace TauCeti.LaurentSeries

/-- The determinant for arbitrary unit weights, including translations with several cycles. -/
theorem det_cyclicMonomialMatrix {S : Type*} [CommRing S] {m : ℕ} [NeZero m]
    (a : ℤ) (u : ZMod m → Sˣ) :
    (cyclicMonomialMatrix a u).det =
      ((Equiv.Perm.sign (Equiv.addRight (a : ZMod m)) : ℤ) : S⸨X⸩) *
        single a ((∏ i, u i : Sˣ) : S) := by
  have he : cyclicMonomialMatrix a u =
      (Matrix.diagonal (fun i : ZMod m ↦
        (C (u i : S) : S⸨X⸩) *
          (↑(unitX ^ ((a + i.val) / m) : S⸨X⸩ˣ) : S⸨X⸩))).submatrix
          (Equiv.addRight (a : ZMod m)).symm id := by
    ext i j : 2
    obtain ⟨k, rfl⟩ := (Equiv.addRight (a : ZMod m)).surjective i
    rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, cyclicMonomialMatrix_apply]
    by_cases hk : k = j
    · subst k
      simp [C_apply, val_unitX_zpow, single_mul_single]
    · simp [hk]
  rw [he, Matrix.det_submatrix_diagonal_addRight, ← map_prod, ← Units.coe_prod, mul_assoc]
  rw [C_apply, val_unitX_zpow, single_mul_single, zero_add, mul_one]

end TauCeti.LaurentSeries
