/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.Modification.Intersection
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Disjoint

import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.GenericPoint
import TauCeti.AlgebraicGeometry.IdealSheaf.IsoLocus

/-!
# Picard descent of exceptional curves

On a surface modification, exceptional curves of the first kind have nonzero
square, so the descent criterion for prime divisors applies. A disjoint family
of such curves in the pullback range descends simultaneously. This applies to
the internal exceptional curves in ToricQConnection §1.3.
-/

public section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData LineBundleClass

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X]
  [IsLocallyNoetherian X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  [IsIntegral Y] [IsNormalScheme Y] [IsLocallyNoetherian Y] (f : X ⟶ Y)
  [IsModification f] {E : X.IdealSheafData}

include k

/-- An exceptional curve of the first kind avoids the contracted locus exactly
when its Picard class comes from the target. -/
theorem disjoint_centre_iff_mem_range_pullback
    (hX : topologicalKrullDim X ≤ 2)
    (hE : E.IsExceptionalCurveOfFirstKind) :
    Disjoint (E.support : Set X) (f ⁻¹' f.centre) ↔
      (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ∈
        Set.range (pullback f) := by
  have := hE.isIntegral_subscheme
  let p : CodimensionOnePoint X :=
    ⟨E.subschemeι (genericPoint E.subscheme),
      hE.isEffectiveCartier.coheight_subschemeι_genericPoint⟩
  have hc : primeDivisorClass p =
      (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ := by
    rw [primeDivisorClass_def, mk_toInvertibleSheaf_congr _ hE.isEffectiveCartier
      E.vanishingIdeal_closure_subschemeι_genericPoint]
  have hp : Chow.classIntersectionNumber k X (primeDivisorClass p) (primeDivisorClass p) ≠ 0 := by
    rw [hc, Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf k _ hE.isEffectiveCartier
      hE.topologicalKrullDim_subscheme.le, hE.intersectionNumber_self]
    have hpos := Scheme.Modules.finrank_cohomology_zero_trivial_pos k (X := E.subscheme)
    omega
  have hs : closure {p.val} = (E.support : Set X) :=
    E.support_eq_closure_subschemeι_genericPoint.symm
  rw [← hc, ← hs]
  exact f.disjoint_centre_iff_primeDivisorClass_mem_range_pullback k hX p hp

/-- For a disjoint family of exceptional curves whose classes descend, the
scheme-theoretic images are disjoint exceptional curves of the first kind.
Their full inverse images recover the given curves. -/
theorem map_pairwise_disjoint_of_mem_range_pullback
    (hX : topologicalKrullDim X ≤ 2)
    {ι : Type*} (C : ι → X.IdealSheafData) (hC : ∀ i, (C i).IsExceptionalCurveOfFirstKind)
    (hd : Pairwise fun i j ↦ Disjoint ((C i).support : Set X) (C j).support)
    (ha : ∀ i, (LineBundleClass.mk (hC i).isEffectiveCartier.toInvertibleSheaf)⁻¹ ∈
      Set.range (pullback f)) :
    (∀ i, ((C i).map f).IsExceptionalCurveOfFirstKind ∧ ((C i).map f).comap f = C i) ∧
      Pairwise fun i j ↦ Disjoint (((C i).map f).support : Set Y) ((C j).map f).support := by
  have h i := ((hC i).disjoint_centre_iff_mem_range_pullback k f hX).mpr (ha i)
  exact ⟨fun i ↦ ⟨(hC i).map_of_disjoint_centre f (h i),
      (C i).comap_map_of_disjoint_centre f (h i)⟩,
    fun i j hij ↦ (C i).disjoint_support_map (C j) f (h i) (h j) (hd hij)⟩

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
