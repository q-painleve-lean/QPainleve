/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Chow.SurfaceIntersection
public import QPainleve.AlgebraicGeometry.Modules.Differentials.Canonical
public import QPainleve.AlgebraicGeometry.IdealSheaf.EulerCharacteristic

import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Adjunction
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections

/-!
# Arithmetic adjunction from surface Riemann–Roch

For an integral effective Cartier curve on a smooth projective surface, the arithmetic
adjunction equation is equivalent to the surface Riemann–Roch equation for its ideal
line bundle. The ideal exact sequence compares the Euler characteristics and the
restriction degree identifies the signs of the two intersection terms.

[Hacking, *Compact Complex Surfaces*, §5.2](https://paulhacking.github.io/surfaces.pdf#page=30)
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules LineBundleClass

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

variable {k : Type u} [Field k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X]
  {I : X.IdealSheafData} [I.subscheme.IsCurveOver k]

/-- Arithmetic adjunction for the effective curve is equivalent to the doubled Riemann–Roch
equation for its ideal line bundle. The arithmetic genus is computed on the given curve,
including when it is singular. -/
theorem two_mul_genus_sub_two_eq_intersection_iff_riemannRoch (hI : I.IsEffectiveCartier)
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    (hconst : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k I.subscheme)) :
    let J := LineBundleClass.mk hI.toInvertibleSheaf
    let K := LineBundleClass.mk (Scheme.canonicalBundle k X 2)
    let B := Chow.classIntersectionNumber k X
    2 * (I.subscheme.genus k : ℤ) - 2 = B J⁻¹ J⁻¹ + B J⁻¹ K ↔
      2 * (eulerCharBelow k J 3 - eulerCharBelow k (1 : LineBundleClass X) 3) = B J J - B J K := by
  intro J K B
  have hK : K = _ := LineBundleClass.mk_canonicalBundle_eq_mk_det (R := k) (X := X) (n := 2)
  rw [hK]
  exact
  two_mul_genus_sub_two_eq_classIntersectionNumber_iff_two_mul_eulerCharBelow_sub_eulerCharBelow_eq
    hI hconst

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

namespace AlgebraicGeometry.Scheme.Hom

variable {k : Type u} [Field k] [IsAlgClosed k] {C X : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
  [C.Over (Spec (.of k))] [C.IsCurveOver k]

/-- For a closed integral curve over an algebraically closed field, arithmetic adjunction
is equivalent to Riemann–Roch for the line bundle of its Cartier ideal in the ambient surface.
The genus is that of the source of the specified closed immersion. -/
theorem two_mul_genus_sub_two_eq_intersection_iff_riemannRoch (i : C ⟶ X)
    [IsClosedImmersion i] [i.IsOver (Spec (.of k))] (hI : i.ker.IsEffectiveCartier) :
    let J := LineBundleClass.mk hI.toInvertibleSheaf
    let K := LineBundleClass.mk (Scheme.canonicalBundle k X 2)
    let B := Chow.classIntersectionNumber k X
    2 * (C.genus k : ℤ) - 2 = B J⁻¹ J⁻¹ + B J⁻¹ K ↔
      2 * (eulerCharBelow k J 3 - eulerCharBelow k (1 : LineBundleClass X) 3) = B J J - B J K := by
  have : IsIntegral i.ker.subscheme := IsIntegral.of_isIso i.toImage
  have : i.ker.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k i.ker.subschemeι
  have hdim : topologicalKrullDim i.ker.subscheme = 1 :=
    (i.toImage.homeomorph.isHomeomorph.topologicalKrullDim_eq).symm.trans
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)
  have : i.ker.subscheme.IsCurveOver k :=
    Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hdim⟩
  have hconst := (i.ker.subscheme.baseRingToGlobalSections_bijective_of_isIntegrallyClosedIn k
    isIntegrallyClosedIn_of_isAlgClosed).surjective
  have hgen : i.ker.subscheme.genus k = C.genus k := by
    simpa only [Scheme.genus_def] using (i.toImage.finrank_cohomology_trivial_of_isIso k 1).symm
  simpa only [hgen] using hI.two_mul_genus_sub_two_eq_intersection_iff_riemannRoch hconst

end AlgebraicGeometry.Scheme.Hom
