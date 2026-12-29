/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
import QPainleve.AlgebraicGeometry.IntersectionNumber.Hom
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic

/-! # Surface intersection with a possibly nonreduced Cartier divisor -/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Chow

open LineBundleClass

universe u

variable (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] {I : Y.IdealSheafData}

/-- The surface pairing with a Cartier divisor equals the
degree on the divisor, without integrality or reducedness assumptions. -/
theorem classIntersectionNumber_eq_intersectionNumber_of_isEffectiveCartier
    (hI : I.IsEffectiveCartier) (hd : topologicalKrullDim I.subscheme ≤ 1)
    (a : LineBundleClass Y) :
    classIntersectionNumber k Y a (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
      LineBundleClass.intersectionNumber k I.subschemeι a := by
  have h := hI.eulerCharBelow_sub_eulerCharBelow_mul_mk_of_dim_lt_two k
    (hd.trans_lt (by decide))
  have hO := h 1
  simp only [one_mul, pullback_one] at hO
  rw [← neg_neg (LineBundleClass.intersectionNumber k I.subschemeι a),
    ← intersectionNumber_inv_of_topologicalKrullDim_le_one k hd,
    classIntersectionNumber_eq, inv_inv,
    LineBundleClass.intersectionNumber_def, eulerDegree_eq_eulerCharBelow_sub]
  linarith [h a⁻¹]

end TauCeti.AlgebraicGeometry.Chow
