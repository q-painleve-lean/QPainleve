/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.Picard
import QPainleve.AlgebraicGeometry.Blowup.Tower.EulerCharacteristic

/-! # Self-intersection of a difference of total exceptional classes -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}
    (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (ht : IsRegularPointTower X T)
    [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]

/-- The square of a difference of distinct total exceptional classes is the negative
sum of the residue degrees, even when the centres are infinitely near. -/
theorem classIntersectionNumber_div_exceptionalClass_self {a b : Fin n} (hne : a ≠ b) :
    Chow.classIntersectionNumber k Y (T.exceptionalClass a / T.exceptionalClass b)
      (T.exceptionalClass a / T.exceptionalClass b) =
        -(ht.centreResidueDegree k a : ℤ) - ht.centreResidueDegree k b := by
  have h₀ := ht.eulerCharBelow_sub_div_exceptionalClass_div k 0 hne (N := 3) le_rfl
  have h₁ := ht.eulerCharBelow_sub_div_exceptionalClass_div k
    (-((0, Pi.single a 1) - (0, Pi.single b 1))) hne (N := 3) le_rfl
  simp only [map_zero, toMul_zero, one_div, Prod.snd_zero, Pi.zero_apply, sub_zero, mul_one,
    mul_zero, add_zero] at h₀
  simp only [map_neg, map_sub, picardHom_apply_single, toMul_neg, toMul_sub, toMul_ofMul,
    Prod.snd_neg, Prod.snd_sub, Pi.neg_apply, Pi.sub_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm] at h₁
  rw [Chow.classIntersectionNumber_eq, ← div_eq_mul_inv]
  linear_combination h₀ - h₁

end TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower
