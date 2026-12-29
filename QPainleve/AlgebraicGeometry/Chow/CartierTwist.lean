/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic
import QPainleve.AlgebraicGeometry.LineBundle.EulerDegree

/-! # Difference of pairings along a Cartier divisor -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hd : topologicalKrullDim I.subscheme ≤ 1)

include hd

/-- Twisting by a Cartier divisor adds the restricted degree. The divisor may
be reducible or nonreduced and the ambient scheme need only be proper. -/
theorem classIntersectionNumber_mul_inv_mk_toInvertibleSheaf_of_isProper
    (L B : LineBundleClass X) :
    classIntersectionNumber k X L (B * (mk hI.toInvertibleSheaf)⁻¹) =
      classIntersectionNumber k X L B + LineBundleClass.intersectionNumber k I.subschemeι L := by
  have h₁ := hI.eulerCharBelow_sub_eulerCharBelow_mul_mk_of_dim_lt_two k
    (hd.trans_lt (by norm_num)) B⁻¹
  have h₂ := hI.eulerCharBelow_sub_eulerCharBelow_mul_mk_of_dim_lt_two k
    (hd.trans_lt (by norm_num)) (L⁻¹ * B⁻¹)
  have he := eulerDegree_mul_of_topologicalKrullDim_le_one k hd
    (pullback I.subschemeι L) (pullback I.subschemeι (L⁻¹ * B⁻¹))
  rw [← pullback_mul, mul_inv_cancel_left] at he
  simp only [LineBundleClass.intersectionNumber_def, eulerDegree_eq_eulerCharBelow_sub] at he ⊢
  simp only [classIntersectionNumber_eq, mul_inv_rev, inv_inv,
    mul_comm (mk hI.toInvertibleSheaf) B⁻¹, ← mul_assoc]
  lia

/-- The Cartier twist formula for all integer powers on a proper scheme. -/
theorem classIntersectionNumber_mul_zpow_inv_mk_toInvertibleSheaf_of_isProper
    (L B : LineBundleClass X) (n : ℤ) :
    classIntersectionNumber k X L (B * ((mk hI.toInvertibleSheaf)⁻¹) ^ n) =
      classIntersectionNumber k X L B +
        n * LineBundleClass.intersectionNumber k I.subschemeι L := by
  have step (i : ℤ) :
      classIntersectionNumber k X L (B * ((mk hI.toInvertibleSheaf)⁻¹) ^ (i + 1)) =
        classIntersectionNumber k X L (B * ((mk hI.toInvertibleSheaf)⁻¹) ^ i) +
          LineBundleClass.intersectionNumber k I.subschemeι L := by
    rw [zpow_add_one, ← mul_assoc,
      classIntersectionNumber_mul_inv_mk_toInvertibleSheaf_of_isProper k hI hd]
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [step, ih, add_mul, one_mul, add_assoc]
  | pred i ih =>
    have h := step (-i - 1)
    rw [sub_add_cancel, ih] at h
    rw [sub_mul, one_mul, ← add_sub_assoc, h, add_sub_cancel_right]

/-- For a Cartier divisor representing the quotient of two classes, the difference
of their pairings is the degree on the divisor. Only the divisor needs to have
dimension at most one. -/
theorem classIntersectionNumber_sub_of_div_eq_inv_mk
    {A B : LineBundleClass X}
    (h : A / B = (mk hI.toInvertibleSheaf)⁻¹) (L : LineBundleClass X) :
    classIntersectionNumber k X L A - classIntersectionNumber k X L B =
      LineBundleClass.intersectionNumber k I.subschemeι L := by
  rw [show A = B * (mk hI.toInvertibleSheaf)⁻¹ by rw [← h, mul_div_cancel],
    classIntersectionNumber_mul_inv_mk_toInvertibleSheaf_of_isProper k hI hd,
    add_sub_cancel_left]

end TauCeti.AlgebraicGeometry.Chow
