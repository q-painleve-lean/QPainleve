/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.Picard
import TauCeti.AlgebraicGeometry.Blowup.Point.EulerCharacteristic

/-!
# Euler characteristics in the Picard marking of a tower

Each point contributes a quadratic term weighted by its residue degree.
As the coordinates refer to total transforms, the contributions stay
diagonal even for infinitely near points.
-/

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry LineBundleClass

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}
  (k : Type u) [Field k] [X.Over (Spec (.of k))]

local notation "Pic" Z:arg => Additive (LineBundleClass Z)

variable [IsProper (X ↘ Spec (.of k))] (hT : IsRegularPointTower X T)
  [hY : Y.Over (Spec (.of k))] [hOver : T.toBase.IsOver (Spec (.of k))]

/-- The change of Euler characteristic for a line bundle in the Picard marking
of a tower of regular closed points of local dimension two. -/
theorem two_mul_eulerCharBelow_sub_picardHom
    (a : Pic X × (Fin n → ℤ)) {N : ℕ} (hN : 3 ≤ N) :
    2 * (eulerCharBelow k (T.picardHom a).toMul N - eulerCharBelow k a.1.toMul N) =
      ∑ i, (hT.centreResidueDegree k i : ℤ) * (a.2 i * (1 - a.2 i)) := by
  induction Y, n, T, hY, hOver, hT using
      IsRegularPointTower.induction_on_over (S := Spec (.of k)) with
  | nil => simp
  | @snoc n Y T hT p hp hreg hdim _ _ _ _ _ hcomp ih =>
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    have : IsProper (Y ↘ Spec (.of k)) :=
      inferInstanceAs (IsProper (T.toBase ≫ (X ↘ Spec (.of k))))
    have hstep := two_mul_eulerCharBelow_pointBlowup_exceptional_twist_sub_base p k hp hdim
      (T.picardHom (a.1, a.2 ∘ Fin.castSucc)).toMul (a.2 (Fin.last n)) hN
    rw [zpow_neg, ← inv_zpow, ← Scheme.IdealSheafData.blowupExceptionalClass_def,
      ← picardHom_snoc_toMul] at hstep
    rw [Fin.sum_univ_castSucc, centreResidueDegree_snoc_last k hT hp hreg hdim]
    simp only [centreResidueDegree_snoc_castSucc k hT hp hreg hdim]
    refine Eq.trans ?_ (congrArg₂ (· + ·) (ih (a.1, a.2 ∘ Fin.castSucc)) hstep)
    rw [← mul_add, add_comm (_ - _), sub_add_sub_cancel]

/-- Adding a total exceptional divisor changes the Euler characteristic by
the negative of its old coefficient, weighted by the degree of the centre. -/
theorem eulerCharBelow_mul_exceptionalClass_sub
    (a : Pic X × (Fin n → ℤ)) (i : Fin n) {N : ℕ} (hN : 3 ≤ N) :
    eulerCharBelow k ((T.picardHom a).toMul * T.exceptionalClass i) N -
      eulerCharBelow k (T.picardHom a).toMul N =
        -(hT.centreResidueDegree k i : ℤ) * a.2 i := by
  have hb := hT.two_mul_eulerCharBelow_sub_picardHom k (a + (0, Pi.single i 1)) hN
  rw [map_add, picardHom_apply_single, toMul_add, toMul_ofMul, Prod.fst_add, add_zero] at hb
  have he := congrArg₂ (· - ·) hb (hT.two_mul_eulerCharBelow_sub_picardHom k a hN)
  rw [← mul_sub, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i] at he
  · simp only [Prod.snd_add, Pi.add_apply, Pi.single_eq_same] at he
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    rw [he]
    ring
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- Subtracting a total exceptional divisor computes the Euler characteristic
of the restriction to any effective Cartier representative. -/
theorem eulerCharBelow_sub_div_exceptionalClass
    (a : Pic X × (Fin n → ℤ)) (i : Fin n) {N : ℕ} (hN : 3 ≤ N) :
    eulerCharBelow k (T.picardHom a).toMul N -
      eulerCharBelow k ((T.picardHom a).toMul / T.exceptionalClass i) N =
        (hT.centreResidueDegree k i : ℤ) * (1 - a.2 i) := by
  have he := hT.eulerCharBelow_mul_exceptionalClass_sub k (a - (0, Pi.single i 1)) i hN
  simp only [map_sub, picardHom_apply_single, toMul_sub, toMul_ofMul, div_mul_cancel,
    Prod.snd_sub, Pi.sub_apply, Pi.single_eq_same, neg_mul, ← mul_neg, neg_sub] at he
  exact he

/-- The Euler difference for a difference of two distinct total exceptional
classes. This includes the class of a component between two consecutive
blowups at the same boundary point. -/
theorem eulerCharBelow_sub_div_exceptionalClass_div
    (a : Pic X × (Fin n → ℤ)) {i j : Fin n} (hne : i ≠ j) {N : ℕ} (hN : 3 ≤ N) :
    eulerCharBelow k (T.picardHom a).toMul N -
      eulerCharBelow k ((T.picardHom a).toMul / (T.exceptionalClass i / T.exceptionalClass j)) N =
        (hT.centreResidueDegree k i : ℤ) * (1 - a.2 i) +
        (hT.centreResidueDegree k j : ℤ) * a.2 j := by
  have he := hT.eulerCharBelow_mul_exceptionalClass_sub k (a - (0, Pi.single i 1)) j hN
  simp only [map_sub, picardHom_apply_single, toMul_sub, toMul_ofMul, Prod.snd_sub, Pi.sub_apply,
    Pi.single_eq_of_ne hne.symm, sub_zero, neg_mul] at he
  rw [div_div_eq_mul_div, mul_div_right_comm, ← hT.eulerCharBelow_sub_div_exceptionalClass k a i hN,
    ← sub_neg_eq_add, ← he, sub_sub_sub_cancel_right]

end TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower
