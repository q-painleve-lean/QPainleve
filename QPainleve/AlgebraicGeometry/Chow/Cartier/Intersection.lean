/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Chow.Cartier.Twist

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
  simpa only [classIntersectionNumber_one_right, sub_zero] using
    classIntersectionNumber_sub_of_div_eq_inv_mk k hI hd
      (div_one (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) a

end TauCeti.AlgebraicGeometry.Chow
