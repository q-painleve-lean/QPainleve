/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Chow.SurfaceIntersection
public import QPainleve.AlgebraicGeometry.Curves.GenusZero
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic

import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Numerical.Basic
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Numerical.Projective

/-!
# Numerical recognition of exceptional curves

An integral effective Cartier curve over an algebraically closed field is exceptional
of the first kind exactly when it has arithmetic genus zero and self-intersection `-1`.
The self-intersection can be read as the degree of its normal bundle or as the square of
its class on a projective surface. This gives the input to Castelnuovo contraction
from arithmetic adjunction. See Hacking, *Compact Complex Surfaces*, §7.5.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} {I : X.IdealSheafData}

/-- A Cartier curve over an algebraically closed field is exceptional of the first kind
exactly when its arithmetic genus is zero and its normal bundle has degree `-1`. -/
theorem isExceptionalCurveOfFirstKind_iff_genus_eq_zero_and_intersectionNumber
    [I.subscheme.Over (Spec (.of k))] [I.subscheme.IsCurveOver k] (hI : I.IsEffectiveCartier) :
    I.IsExceptionalCurveOfFirstKind ↔ I.subscheme.genus k = 0 ∧
      LineBundleClass.intersectionNumber k I.subschemeι
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = -1 := by
  rw [Scheme.genus_def]
  exact hI.isExceptionalCurveOfFirstKind_iff_finrank_cohomology_one_and_intersectionNumber

/-- On a projective scheme, the normal bundle degree of an integral
Cartier curve can be replaced by the self-intersection of its class in the surface pairing. -/
theorem isExceptionalCurveOfFirstKind_iff_genus_eq_zero_and_classIntersectionNumber
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [I.subscheme.IsCurveOver k]
    (hI : I.IsEffectiveCartier) :
    let a := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
    I.IsExceptionalCurveOfFirstKind ↔
      I.subscheme.genus k = 0 ∧ Chow.classIntersectionNumber k X a a = -1 := by
  rw [Scheme.genus_def]
  exact hI.isExceptionalCurveOfFirstKind_iff_finrank_cohomology_one_and_classIntersectionNumber

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {E : X.IdealSheafData}

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
