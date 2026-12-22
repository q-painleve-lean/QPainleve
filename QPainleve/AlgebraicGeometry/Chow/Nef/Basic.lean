/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Nef
public import QPainleve.AlgebraicGeometry.Chow.SurfaceIntersection
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Basic

/-!
# Intersection with effective divisors on surfaces

On an integral locally factorial projective surface, distinct prime divisors meet
nonnegatively. Thus nefness of an effective divisor is detected by its own components.
For a nef effective divisor, square zero is equivalent to orthogonality to every component.

## References

* O. Debarre, *Introduction to Mori Theory*, §§3.2 and 4.2.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- On an integral locally factorial projective surface, nefness is equivalent to
nonnegative surface intersection with every prime divisor class. -/
public theorem isNef_iff_classIntersectionNumber_nonneg [IsLocallyNoetherian X]
    (hX : topologicalKrullDim X = 2) (a : LineBundleClass X) :
    LineBundleClass.IsNef k (X ↘ Spec (.of k)) a ↔
      ∀ p : CodimensionOnePoint X, 0 ≤
        classIntersectionNumber k X a (LineBundleClass.primeDivisorClass p) := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  simpa only [classIntersectionNumber_comm a] using
    isNef_iff_classIntersectionNumber_primeDivisorClass_nonneg k hX

/-- The intersection of a nef class with an effective Cartier divisor is nonnegative. -/
public theorem classIntersectionNumber_nonneg_of_isNef_of_isEffectiveCartier
    (hX : topologicalKrullDim X = 2) {a : LineBundleClass X}
    (ha : LineBundleClass.IsNef k (X ↘ Spec (.of k)) a)
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    0 ≤ classIntersectionNumber k X a (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  rw [classIntersectionNumber_comm]
  exact ha.classIntersectionNumber_inv_mk_toInvertibleSheaf_nonneg hX hI

variable [IsNoetherian X]

/-- A nef effective Weil divisor has square zero exactly when its class is orthogonal to
each prime divisor in its support. -/
public theorem classIntersectionNumber_weilToLineBundleClassHom_self_eq_zero_iff
    (hX : topologicalKrullDim X = 2) {D : SchemeWeilDivisor X} (hD : 0 ≤ D)
    (hnef : LineBundleClass.IsNef k (X ↘ Spec (.of k))
      (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul) :
    classIntersectionNumber k X (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul
      (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul = 0 ↔
      ∀ p ∈ D.support, classIntersectionNumber k X
        (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul
        (LineBundleClass.primeDivisorClass p) = 0 := by
  rw [← weilToLineBundleClassHom_mem_orthogonal_boundaryLattice_iff_of_isNef k hX hD hnef,
    mem_orthogonal_boundaryLattice_iff k hX.le]
  simp only [classIntersectionNumber_comm (LineBundleClass.primeDivisorClass _)]

end TauCeti.AlgebraicGeometry.Chow
