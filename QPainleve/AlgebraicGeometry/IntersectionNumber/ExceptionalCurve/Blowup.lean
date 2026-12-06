/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Blowup

public import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import QPainleve.AlgebraicGeometry.Blowup.Integral
import TauCeti.AlgebraicGeometry.Blowup.Modification
import QPainleve.AlgebraicGeometry.Blowup.Smooth
import QPainleve.AlgebraicGeometry.Blowup.StrictTransform.Basic
import QPainleve.AlgebraicGeometry.CartierDivisor.Support
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.AlgebraicGeometry.Morphisms.Finite
import QPainleve.AlgebraicGeometry.Morphisms.IsoLocus
import QPainleve.AlgebraicGeometry.Morphisms.Modification.Birational
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Finite
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# Lifting a contraction of an exceptional curve to a blowup

If the inverse image of the center is an exceptional curve of the first kind, a
proper morphism that is an isomorphism off the center lifts finitely to the blowup.
The degree-one conormal prevents the lift from contracting the exceptional curve
again. For a modification, normality of the blowup then gives an isomorphism.

See [Stacks Project, Lemma 54.16.4](https://stacks.math.columbia.edu/tag/0C2L).
-/

public section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

open LineBundleClass

variable {X Y : Scheme.{u}} {E : X.IdealSheafData} {I : Y.IdealSheafData}

/-- A modification of a Noetherian integral scheme from a regular scheme is the blowup of a
closed point of local dimension two if its centre is that point, the point is regular, and its
scheme-theoretic fiber is an exceptional curve of the first kind. -/
theorem isIso_blowupLift_of_regular_contraction_point [IsRegular X] [IsIntegral Y] [IsNoetherian Y]
    {p : Y} [IsRegularLocalRing (Y.presheaf.stalk p)]
    (hE : E.IsExceptionalCurveOfFirstKind) (f : X ⟶ Y) [IsModification f]
    (hc : f.centre = {p}) (hdim : ringKrullDim (Y.presheaf.stalk p) = 2)
    (hI : (Y.fromSpecResidueField p).ker.comap f = E) :
    IsIso ((Y.fromSpecResidueField p).ker.blowupLift f (hI.symm ▸ hE.isEffectiveCartier)) := by
  have hp : IsClosed ({p} : Set Y) := hc ▸ f.isClosed_centre
  have hmem (y : Y) : y ∈ (Y.fromSpecResidueField p).ker.support.compl ↔ y ≠ p := by
    rw [← SetLike.mem_coe, Closeds.coe_compl,
      Scheme.support_ker_fromSpecResidueField_of_isClosed hp, Set.mem_compl_iff,
      Set.mem_singleton_iff]
  have hU : (Y.fromSpecResidueField p).ker.support.compl ≤ f.isoLocus := by
    intro y hy
    have hy' : y ∉ ({p} : Set Y) := fun h ↦ (hmem y).mp hy (Set.mem_singleton_iff.mp h)
    simpa only [← SetLike.mem_coe, ← hc, Scheme.Hom.centre_def,
      Set.mem_compl_iff, not_not] using hy'
  have : IsRegular Y := f.isRegular_of_isRegularLocalRing_of_mem_centre fun y hy ↦ by
    rw [hc, Set.mem_singleton_iff] at hy
    subst y
    infer_instance
  have : IsRegular (Y.fromSpecResidueField p).ker.blowup :=
    Y.ker_fromSpecResidueField_eq_vanishingIdeal p ▸ isRegular_blowup_closed_point hdim hp
  exact hE.isIso_blowupLift f hI hU

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
