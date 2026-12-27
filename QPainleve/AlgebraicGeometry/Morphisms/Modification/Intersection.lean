/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProperIntersection
public import QPainleve.AlgebraicGeometry.Morphisms.Modification.Fiber
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.IntersectionNumber.CurveImage
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear

/-!
# Picard descent of prime divisors on a surface modification

A prime divisor avoids the exceptional locus exactly when its class pulls back,
assuming nonzero square only if it is contracted. A contracted prime is orthogonal
to all pullbacks. Every point over the centre lies on a contracted prime, and two
distinct prime divisors meeting there have positive intersection.
-/

public section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData LineBundleClass

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [IsIntegral X]
  [IsLocallyNoetherian X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (f : X ⟶ Y)

variable [IsProper (X ↘ Spec (.of k))] in
/-- A prime divisor mapping to a closed point is orthogonal to every pullback. -/
theorem classIntersectionNumber_pullback_primeDivisorClass_eq_zero_of_isClosed
    (hX : topologicalKrullDim X ≤ 2)
    (q : CodimensionOnePoint X) (hq : IsClosed ({f q.val} : Set Y)) (a : LineBundleClass Y) :
    Chow.classIntersectionNumber k X (pullback f a) (primeDivisorClass q) = 0 := by
  rw [Chow.classIntersectionNumber_primeDivisorClass_right k hX]
  exact intersectionNumber_pullback_eq_zero_of_height_eq_zero k f q.val
    (Scheme.height_of_isClosed hq) a

variable [X.IsProjectiveOver k] [IsIntegral Y] [IsNormalScheme Y] [IsModification f]

/-- A prime orthogonal to every contracted curve avoids the exceptional locus
provided that, if contracted, it has nonzero square. -/
theorem image_closure_subset_isoLocus_of_orthogonal
    (hX : topologicalKrullDim X ≤ 2)
    (p : CodimensionOnePoint X)
    (hp : f p.val ∈ f.centre →
      Chow.classIntersectionNumber k X (primeDivisorClass p) (primeDivisorClass p) ≠ 0)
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
    exact hp (he.symm ▸ hc) hzero
  have hpos := (Chow.classIntersectionNumber_primeDivisorClass_pos_iff k hX hpq).mpr
    ⟨x, hx, specializes_iff_mem_closure.mp hzx⟩
  exact (ne_of_gt hpos) hzero

variable [IsLocallyNoetherian Y]

/-- Pullback membership detects disjointness from the contracted locus.
Nonzero self-intersection is required only when the prime is contracted. -/
theorem disjoint_centre_iff_primeDivisorClass_mem_range_pullback
    (hX : topologicalKrullDim X ≤ 2) (p : CodimensionOnePoint X)
    (hp : f p.val ∈ f.centre →
      Chow.classIntersectionNumber k X (primeDivisorClass p) (primeDivisorClass p) ≠ 0) :
    Disjoint (closure {p.val}) (f ⁻¹' f.centre) ↔ primeDivisorClass p ∈ Set.range (pullback f) := by
  constructor
  · intro hd
    rw [primeDivisorClass_def]
    apply IsEffectiveCartier.inv_mk_toInvertibleSheaf_mem_range_pullback_of_disjoint_centre _ f
    rw [support_vanishingIdeal]
    exact hd
  · rintro ⟨a, ha⟩
    rw [← f.image_subset_isoLocus_iff]
    refine f.image_closure_subset_isoLocus_of_orthogonal k hX p hp fun q hq ↦ ?_
    rw [← ha]
    have hY := (f.isClosedMap.specializingMap.topologicalKrullDim_le_of_surjective
      f.surjective).trans hX
    exact f.classIntersectionNumber_pullback_primeDivisorClass_eq_zero_of_isClosed k hX q
      (mem_closedPoints_iff.mp (f.centre_subset_closedPoints hY hq)) a

end AlgebraicGeometry.Scheme.Hom
