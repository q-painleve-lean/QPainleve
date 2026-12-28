/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Boundary
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.CartierTwist
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Nef
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ClosedPoint
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import QPainleve.AlgebraicGeometry.CartierDivisor.Excision
public import QPainleve.AlgebraicGeometry.Morphisms.Smooth.Factorial
public import QPainleve.AlgebraicGeometry.Scheme.LocalDimension
public import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.AlgebraicGeometry.IntersectionNumber.CurveImage
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import QPainleve.AlgebraicGeometry.IdealSheaf.ClosedImmersion

/-!
# Surface intersection and restriction to a curve

The surface intersection pairing with the class of a Cartier curve is the degree
of the restricted line bundle. Twisting by the curve changes the pairing by that
same degree, independently of the starting twist. Distinct prime divisors meet
nonnegatively, and intersection with a Weil divisor class is the sum over its components.
The prime curves supported on a boundary ideal define an orthogonal sublattice.

## References

* O. Debarre, *Introduction to Mori Theory*, §3.2, Theorem 3.6 and formula (3.3).
* The Stacks Project, Definition 33.45.3 (tag 0BEP).
* Tau Ceti's `LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_nonneg`
  for nonnegativity of proper intersections.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

open LineBundleClass

/-- A prime divisor mapping to a closed point is orthogonal to every pullback. -/
public theorem classIntersectionNumber_pullback_primeDivisorClass_eq_zero_of_isClosed
    (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [IsIntegral X] [IsLocallyNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] (f : X ⟶ Y)
    (hX : topologicalKrullDim X ≤ 2)
    (q : CodimensionOnePoint X) (hq : IsClosed ({f q.val} : Set Y)) (a : LineBundleClass Y) :
    Chow.classIntersectionNumber k X (pullback f a) (primeDivisorClass q) = 0 := by
  rw [Chow.classIntersectionNumber_primeDivisorClass_right k hX]
  exact intersectionNumber_pullback_eq_zero_of_height_eq_zero k f q.val
    (Scheme.height_of_isClosed hq) a

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.Chow

section

variable (k : Type u) [Field k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsProjectiveOver k]

/-- The surface intersection with the class of an integral effective Cartier curve equals
the degree of restriction to that curve. -/
public theorem classIntersectionNumber_eq_intersectionNumber_subschemeι
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    [IsIntegral I.subscheme] (hC : topologicalKrullDim I.subscheme = 1) (a : LineBundleClass X) :
    classIntersectionNumber k X a (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
      LineBundleClass.intersectionNumber k I.subschemeι a :=
  (classIntersectionNumber_comm _ _).trans
    (classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI hC.le a)

/-- The surface intersection with a closed integral Cartier curve equals the degree on the
given curve, with its specified immersion over the base field. -/
public theorem classIntersectionNumber_eq_intersectionNumber_of_isEffectiveCartier_ker
    {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [IsIntegral C] (i : C ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hC : topologicalKrullDim C = 1) (hi : i.ker.IsEffectiveCartier) (a : LineBundleClass X) :
    classIntersectionNumber k X a (LineBundleClass.mk hi.toInvertibleSheaf)⁻¹ =
      LineBundleClass.intersectionNumber k i a :=
  (classIntersectionNumber_comm _ _).trans
    (classIntersectionNumber_inv_mk_ker k i (comp_over i _).symm hi hC.le a)

open Scheme.IdealSheafData

section Factorial

variable [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- Intersection with the prime class of an integral closed curve computes the degree
on that curve with its given closed immersion. -/
public theorem classIntersectionNumber_primeDivisorClass_eq_intersectionNumber_of_isClosedImmersion
    [IsLocallyNoetherian X] (hX : topologicalKrullDim X = 2)
    {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsIntegral C]
    (i : C ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hC : topologicalKrullDim C = 1) (a : LineBundleClass X) :
    let p : CodimensionOnePoint X :=
      ⟨i (genericPoint C), i.coheight_apply_genericPoint_eq_one_of_dim_eq_two k hX hC⟩
    classIntersectionNumber k X a (LineBundleClass.primeDivisorClass p) =
      LineBundleClass.intersectionNumber k i a := by
  intro p
  have hp : (vanishingIdeal ⟨closure {(p : X)}, isClosed_closure⟩).IsEffectiveCartier :=
    isEffectiveCartier_vanishingIdeal_closure_singleton p.property
  have he := i.ker_eq_vanishingIdeal_closure_genericPoint
  have hi : i.ker.IsEffectiveCartier := he ▸ hp
  rw [LineBundleClass.primeDivisorClass_def, ← LineBundleClass.mk_toInvertibleSheaf_congr hi hp he]
  exact classIntersectionNumber_eq_intersectionNumber_of_isEffectiveCartier_ker k i hC hi a

/-- Intersecting with the `n`th tensor power scales the intersection by `n`. -/
public theorem classIntersectionNumber_pow_right (hX : topologicalKrullDim X = 2)
    (a b : LineBundleClass X) (n : ℕ) :
    classIntersectionNumber k X a (b ^ n) = (n : ℤ) * classIntersectionNumber k X a b := by
  simpa only [zpow_natCast] using classIntersectionNumber_zpow_right k hX.le a b n

/-- The intersection of an `n`th tensor power with another class scales by `n`. -/
public theorem classIntersectionNumber_pow_left (hX : topologicalKrullDim X = 2)
    (a b : LineBundleClass X) (n : ℕ) :
    classIntersectionNumber k X (a ^ n) b = (n : ℤ) * classIntersectionNumber k X a b := by
  simpa only [zpow_natCast] using classIntersectionNumber_zpow_left k hX.le a b n

end Factorial

end

section SmoothSurface

variable (k : Type u) [Field k] (X : Scheme.{u})
  [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]

/-- The integral Picard intersection form of a smooth integral projective surface. -/
public noncomputable def intersectionBilinForm :
    LinearMap.BilinForm ℤ (Additive (LineBundleClass X)) :=
  letI := (X ↘ Spec (.of k)).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
  classIntersectionForm k (topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (X ↘ Spec (.of k)) (n := 2)).le

/-- On a smooth surface the Picard pairing is the class intersection form with the
dimension bound and local factoriality supplied by smoothness. -/
public theorem intersectionBilinForm_def :
    letI := (X ↘ Spec (.of k)).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
    intersectionBilinForm k X = classIntersectionForm k
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k)) (n := 2)).le :=
  (rfl)

@[simp]
public theorem intersectionBilinForm_apply (x y : Additive (LineBundleClass X)) :
    intersectionBilinForm k X x y = classIntersectionNumber k X x.toMul y.toMul := by
  rw [intersectionBilinForm_def, classIntersectionForm_apply]

/-- The integral intersection pairing of a smooth projective surface is symmetric. -/
public theorem isSymm_intersectionBilinForm : (intersectionBilinForm k X).IsSymm :=
  ⟨fun _ _ ↦ by simp only [intersectionBilinForm_apply, classIntersectionNumber_comm]⟩

/-- Symmetry of the intersection pairing in Picard coordinates with one negative
square per exceptional label. -/
public theorem isSymm_intersectionBilinForm_prod_neg_dotProductBilin {ι : Type*} [Fintype ι] :
    ((intersectionBilinForm k X).prod
      (-(dotProductBilin ℤ ℤ : LinearMap.BilinForm ℤ (ι → ℤ)))).IsSymm :=
  LinearMap.BilinForm.isSymm_prod_iff.mpr
    ⟨isSymm_intersectionBilinForm k X, TauCeti.isSymm_dotProductBilin.neg⟩

end SmoothSurface

end TauCeti.AlgebraicGeometry.Chow

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} [IsIntegral X]

/-- The Picard sublattice orthogonal to the prime curves in the support of a boundary
ideal on a smooth integral projective surface. -/
public noncomputable def boundaryOrthogonal
    (D : X.IdealSheafData) (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] :
    Submodule ℤ (Additive (LineBundleClass X)) :=
  letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  letI := (X ↘ Spec (.of k)).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
  (Chow.intersectionBilinForm k X).orthogonal
    (Scheme.Opens.primeDivisorSpanCompl D.support.compl)

/-- The boundary orthogonal is computed using the intersection form and the span of the
prime divisors in the complement of the boundary open. -/
public theorem boundaryOrthogonal_def
    (D : X.IdealSheafData) (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] :
    letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    letI := (X ↘ Spec (.of k)).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
    D.boundaryOrthogonal k = (Chow.intersectionBilinForm k X).orthogonal
      (Scheme.Opens.primeDivisorSpanCompl D.support.compl) :=
  (rfl)

end AlgebraicGeometry.Scheme.IdealSheafData
