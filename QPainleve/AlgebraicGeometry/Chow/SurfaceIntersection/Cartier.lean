/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
import QPainleve.AlgebraicGeometry.IntersectionNumber.Hom

/-! # Surface intersection with a possibly nonreduced projective Cartier divisor -/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Chow

open LineBundleClass

universe u

variable (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] {I : Y.IdealSheafData}
    [I.subscheme.IsProjectiveOver k]

/-- The surface pairing with a projective Cartier divisor equals the
degree on the divisor, without integrality or reducedness assumptions. -/
theorem classIntersectionNumber_eq_intersectionNumber_of_isProjectiveOver
    (hI : I.IsEffectiveCartier) (hd : topologicalKrullDim I.subscheme ≤ 1)
    (a : LineBundleClass Y) :
    classIntersectionNumber k Y a (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
      LineBundleClass.intersectionNumber k I.subschemeι a := by
  have he := classIntersectionNumber_inv_mk_toInvertibleSheaf_inv k I hI hd a⁻¹
  rwa [inv_inv, intersectionNumber_inv_of_topologicalKrullDim_le_one k hd,
    neg_neg, classIntersectionNumber_comm] at he

end TauCeti.AlgebraicGeometry.Chow
