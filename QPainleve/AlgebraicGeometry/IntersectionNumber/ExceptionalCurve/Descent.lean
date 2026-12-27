/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProperIntersection
public import QPainleve.AlgebraicGeometry.Morphisms.Modification.Fiber
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Disjoint
import TauCeti.AlgebraicGeometry.IntersectionNumber.CurveImage
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.IsoLocus
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.GenericPoint
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension

/-!
# Picard descent of exceptional curves

Let `f : X ⟶ Y` be a modification of surfaces with locally factorial projective
source and normal target. If a prime curve of nonzero self-intersection is
orthogonal to every contracted curve, then the modification is an isomorphism
near its image. Indeed a point above the centre lies on a contracted prime.
Distinct prime curves meeting at that point have positive intersection.

For an exceptional curve of the first kind this gives a criterion for avoiding
the contracted locus in terms of Picard pullback. Applying it to the internal
exceptional curves of a marked toric surface lets a disjoint family descend
simultaneously through an entire sequence of boundary contractions.
-/

public section

open CategoryTheory Order TopologicalSpace TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData LineBundleClass

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X]
  [IsLocallyNoetherian X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  [IsIntegral Y] [IsNormalScheme Y] [IsLocallyNoetherian Y] (f : X ⟶ Y)
  [IsModification f]

attribute [local instance] specializationOrder

/-- A contracted prime is orthogonal to pullbacks of all divisor classes. -/
theorem classIntersectionNumber_pullback_primeDivisorClass_eq_zero_of_mem_centre
    (hX : topologicalKrullDim X ≤ 2) (hY : topologicalKrullDim Y ≤ 2)
    (q : CodimensionOnePoint X) (hq : f q.val ∈ f.centre) (a : LineBundleClass Y) :
    Chow.classIntersectionNumber k X (pullback f a) (primeDivisorClass q) = 0 := by
  have hclosed := mem_closedPoints_iff.mp (f.centre_subset_closedPoints hY hq)
  have hz0 : Order.height (f q.val) = 0 := by
    apply Order.height_eq_zero.mpr
    intro w hw
    have hw' : w = f q.val := (Scheme.le_iff_specializes.mp hw).mem_closed hclosed rfl
    exact le_of_eq hw'.symm
  have hcart := isEffectiveCartier_vanishingIdeal_closure_singleton q.property
  rw [primeDivisorClass_def,
    Chow.classIntersectionNumber_comm,
    Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf k _ hcart
      (hcart.topologicalKrullDim_subscheme_le (d := 1) (by simpa using hX))]
  exact intersectionNumber_pullback_eq_zero_of_height_eq_zero k f q.val hz0 a

omit [IsLocallyNoetherian Y] in
/-- A prime curve of nonzero square avoids the exceptional locus if it is
orthogonal to every contracted curve. -/
theorem image_closure_subset_isoLocus_of_orthogonal
    (hX : topologicalKrullDim X ≤ 2)
    (p : CodimensionOnePoint X)
    (hp : Chow.classIntersectionNumber k X (primeDivisorClass p) (primeDivisorClass p) ≠ 0)
    (ha : ∀ q : CodimensionOnePoint X, f q.val ∈ f.centre →
      Chow.classIntersectionNumber k X (primeDivisorClass p) (primeDivisorClass q) = 0) :
    f '' closure {p.val} ⊆ f.isoLocus := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  rintro _ ⟨x, hx, rfl⟩
  by_contra h
  have hc : f x ∈ f.centre := by simpa [Scheme.Hom.centre_def] using h
  obtain ⟨z, hz, he, hzx⟩ := f.exists_coheight_one_specializes_of_mem_centre hX hc
  let q : CodimensionOnePoint X := ⟨z, hz⟩
  have hzero := ha q (he.symm ▸ hc)
  have hpq : p ≠ q := by
    rintro rfl
    exact hp hzero
  have hpos := (Chow.classIntersectionNumber_primeDivisorClass_pos_iff k hX hpq).mpr
    ⟨x, hx, specializes_iff_mem_closure.mp hzx⟩
  exact (ne_of_gt hpos) hzero

end AlgebraicGeometry.Scheme.Hom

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
    (hX : topologicalKrullDim X ≤ 2) (hY : topologicalKrullDim Y ≤ 2)
    (hE : E.IsExceptionalCurveOfFirstKind) :
    Disjoint (E.support : Set X) (f ⁻¹' f.centre) ↔
      (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ∈
        Set.range (pullback f) := by
  constructor
  · intro h
    have hc := (hE.map_of_disjoint_centre f h).isEffectiveCartier
    have hi := E.comap_map_of_disjoint_centre f h
    refine ⟨(LineBundleClass.mk hc.toInvertibleSheaf)⁻¹, ?_⟩
    rw [pullback_inv, hc.pullback_mk_toInvertibleSheaf (hi.symm ▸ hE.isEffectiveCartier),
      mk_toInvertibleSheaf_congr _ hE.isEffectiveCartier hi]
  · have := hE.isIntegral_subscheme
    let p : CodimensionOnePoint X :=
      ⟨E.subschemeι (genericPoint E.subscheme),
        hE.isEffectiveCartier.coheight_subschemeι_genericPoint⟩
    have he : vanishingIdeal ⟨closure {p.val}, isClosed_closure⟩ = E :=
      E.vanishingIdeal_closure_subschemeι_genericPoint
    have hs : closure {p.val} = (E.support : Set X) := by
      rw [← he, support_vanishingIdeal]
      rfl
    have hc : primeDivisorClass p =
        (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ := by
      rw [primeDivisorClass_def, mk_toInvertibleSheaf_congr _ hE.isEffectiveCartier he]
    rw [← hc, ← f.image_subset_isoLocus_iff, ← hs]
    rintro ⟨a, ha⟩
    apply f.image_closure_subset_isoLocus_of_orthogonal k hX p
    · rw [hc, Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf k _ hE.isEffectiveCartier
        hE.topologicalKrullDim_subscheme.le, hE.intersectionNumber_self]
      have hpos := Scheme.Modules.finrank_cohomology_zero_trivial_pos k (X := E.subscheme)
      omega
    · intro q hq
      rw [← ha]
      exact f.classIntersectionNumber_pullback_primeDivisorClass_eq_zero_of_mem_centre
        k hX hY q hq a

/-- For a disjoint family of exceptional curves whose classes descend, the
scheme-theoretic images are disjoint exceptional curves of the first kind.
Their full inverse images recover the given curves. -/
theorem map_pairwise_disjoint_of_mem_range_pullback
    (hX : topologicalKrullDim X ≤ 2) (hY : topologicalKrullDim Y ≤ 2)
    {ι : Type*} (C : ι → X.IdealSheafData) (hC : ∀ i, (C i).IsExceptionalCurveOfFirstKind)
    (hd : Pairwise fun i j ↦ Disjoint ((C i).support : Set X) (C j).support)
    (ha : ∀ i, (LineBundleClass.mk (hC i).isEffectiveCartier.toInvertibleSheaf)⁻¹ ∈
      Set.range (pullback f)) :
    (∀ i, ((C i).map f).IsExceptionalCurveOfFirstKind ∧ ((C i).map f).comap f = C i) ∧
      Pairwise fun i j ↦ Disjoint (((C i).map f).support : Set Y) ((C j).map f).support := by
  have h i := ((hC i).disjoint_centre_iff_mem_range_pullback k f hX hY).mpr (ha i)
  exact ⟨fun i ↦ ⟨(hC i).map_of_disjoint_centre f (h i),
      (C i).comap_map_of_disjoint_centre f (h i)⟩,
    fun i j hij ↦ (C i).disjoint_support_map (C j) f (h i) (h j) (hd hij)⟩

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
