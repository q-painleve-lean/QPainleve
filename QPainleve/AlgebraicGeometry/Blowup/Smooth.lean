/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import Mathlib.RingTheory.Jacobson.Ring
import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
import TauCeti.AlgebraicGeometry.Blowup.Point.Smooth
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# Exceptional curves and smoothness of point blowups

The exceptional divisor of the blowup of a regular closed point of local dimension two is
integral. Over a perfect field, the blowup of a smooth surface at any closed point is smooth of
relative dimension two. Both are deduced from the corresponding results of Tau Ceti; over a
perfect field the residue field of the center is finite and separable, so the center is étale
over the base.

## References

* [The Stacks Project, Lemma 54.3.1](https://stacks.math.columbia.edu/tag/0AGQ).
-/

public section

open CategoryTheory Limits TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {p : X}

local notation "Iₚ" =>
  vanishingIdeal (Closeds.mk (closure (Set.singleton p)) isClosed_closure)

/-- The exceptional subscheme of the blowup of a regular closed point of local dimension
two is integral. The affine comparison identifies it with a projective line over the
residue field of the center. -/
theorem isIntegral_exceptional_blowup_closed_point
    [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) (hp : IsClosed ({p} : Set X)) :
    IsIntegral ((Iₚ).comap (Iₚ).blowupToBase).subscheme := by
  have h := (isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint p hp
    hdim).isIntegral_subscheme
  rwa [X.ker_fromSpecResidueField_eq_vanishingIdeal p] at h

/-- The exceptional subscheme of the blowup of a closed point of a smooth surface over a
field is integral. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isIntegral_exceptional_blowup_of_closedPoint
    {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f]
    (hp : IsClosed ({p} : Set X)) :
    let I := (X.fromSpecResidueField p).ker
    IsIntegral (I.comap I.blowupToBase).subscheme := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have := isRegularLocalRing_stalk_of_smooth f p
  exact (isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint p hp
    (((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f 2).mp
      inferInstance).2 p hp)).isIntegral_subscheme

/-- Over the isomorphism locus of a morphism, a regular two-dimensional stalk on the target
gives an integral exceptional subscheme in the blowup of the corresponding closed point on
the source. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isIntegral_exceptional_blowup_of_mem_isoLocus
    {Y : Scheme.{u}} (f : X ⟶ Y)
    [IsRegularLocalRing (Y.presheaf.stalk (f p))]
    (hdim : ringKrullDim (Y.presheaf.stalk (f p)) = 2) (hp : IsClosed ({p} : Set X))
    (h : f p ∈ f.isoLocus) :
    IsIntegral ((Iₚ).comap (Iₚ).blowupToBase).subscheme := by
  have : IsIso (f.stalkMap p) := f.isIso_stalkMap_of_mem_isoLocus h
  let e := (asIso (f.stalkMap p)).commRingCatIsoToRingEquiv
  have : IsRegularLocalRing (X.presheaf.stalk p) := .of_ringEquiv e
  exact isIntegral_exceptional_blowup_closed_point
    ((ringKrullDim_eq_of_ringEquiv e).symm.trans hdim) hp

/-- Over a perfect field, blowing up a closed point of a smooth surface gives a smooth surface
of the same relative dimension. -/
theorem smoothOfRelativeDimension_blowup_closed_point {k : Type u} [Field k] [PerfectField k]
    (g : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 g] (hp : IsClosed ({p} : Set X)) :
    SmoothOfRelativeDimension 2 ((Iₚ).blowupToBase ≫ g) := by
  have : Smooth g := SmoothOfRelativeDimension.smooth 2 g
  have : IsClosedImmersion (X.fromSpecResidueField p) :=
    isClosed_singleton_iff_isClosedImmersion.mp hp
  let : Algebra k (X.residueField p) := (Spec.preimage (X.fromSpecResidueField p ≫ g)).hom.toAlgebra
  have he : Spec.algebraMap k (X.residueField p) = X.fromSpecResidueField p ≫ g :=
    Spec.map_preimage _
  have hft : LocallyOfFiniteType (Spec.algebraMap k (X.residueField p)) := he ▸ inferInstance
  have : Algebra.FiniteType k (X.residueField p) := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft)
  have : Module.Finite k (X.residueField p) := finite_of_finite_type_of_isJacobsonRing _ _
  have : Algebra.IsSeparable k (X.residueField p) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Etale (X.fromSpecResidueField p ≫ g) := he ▸ inferInstance
  have h := g.smoothOfRelativeDimension_blowupToBase_comp_of_closedPoint (n := 2) hp
  rwa [X.ker_fromSpecResidueField_eq_vanishingIdeal p] at h

end AlgebraicGeometry.Scheme.IdealSheafData
