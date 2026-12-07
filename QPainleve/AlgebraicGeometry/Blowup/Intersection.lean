/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Blowup
public import QPainleve.AlgebraicGeometry.Blowup.Exceptional.Class
public import QPainleve.AlgebraicGeometry.Chow.SurfaceIntersection
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import QPainleve.AlgebraicGeometry.Blowup.Exceptional.EulerCharacteristic
import QPainleve.AlgebraicGeometry.Blowup.Exceptional.FirstKind
import QPainleve.AlgebraicGeometry.Blowup.Point.Cohomology
import QPainleve.AlgebraicGeometry.Blowup.Projective.Global
import QPainleve.AlgebraicGeometry.Blowup.StrictTransform.Residual
import QPainleve.AlgebraicGeometry.Blowup.Smooth
import QPainleve.AlgebraicGeometry.Chow.Isomorphism
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Pullback
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed

/-!
# The intersection pairing on a point blowup

Pullback along a point blowup preserves the Euler-characteristic pairing. The exceptional
curve is orthogonal to the pullback and has square `-1` over an algebraically closed field.
The square of a strict transform drops by the square of its multiplicity at the center.
The sign convention is that the positive exceptional class is the inverse of the class of
its ideal sheaf.

The intersection formulas are those of P. Hacking, *583C Lecture Notes (Compact Complex
Surfaces)*, Proposition 7.1. We use the cohomology comparison for point blowups and the
comparison of surface intersection with degree on the exceptional curve.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X : Scheme.{u}} (p : X)

local notation "Iₚ" => Scheme.Hom.ker (Scheme.fromSpecResidueField X p)
local notation "π" => blowupToBase Iₚ
local notation "E" => comap Iₚ π
local notation "eₚ" =>
  (LineBundleClass.mk
    (IsEffectiveCartier.toInvertibleSheaf (isEffectiveCartier_comap_blowupToBase Iₚ)))⁻¹

open LineBundleClass

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]

/-- Pulling both classes back to the blowup of a regular closed point of local dimension two
preserves their intersection pairing. -/
theorem classIntersectionNumber_pullback_pointBlowup [IsLocallyNoetherian X]
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) (a b : LineBundleClass X) :
    letI : (Iₚ).blowup.Over (Spec (.of k)) := ⟨π ≫ X ↘ Spec (.of k)⟩
    classIntersectionNumber k (Iₚ).blowup
      (pullback π a) (pullback π b) = classIntersectionNumber k X a b := by
  rw [X.ker_fromSpecResidueField_eq_vanishingIdeal p]
  let J := vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩
  let : J.blowup.Over (Spec (.of k)) := ⟨J.blowupToBase ≫ X ↘ Spec (.of k)⟩
  let : J.blowupToBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  exact classIntersectionNumber_pullback_blowupToBase (k := k) hp hdim a b

variable [IsAlgClosed k] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]

/-- At a closed point of a smooth projective surface over an algebraically closed field,
the residue-degree weight in the blowup intersection form is one. -/
theorem classIntersectionNumber_pointBlowup_of_isAlgClosed [X.IsProjectiveOver k]
    (hp : IsClosed ({p} : Set X)) (a b : LineBundleClass X) (m n : ℤ) :
    letI : (Iₚ).blowup.Over (Spec (.of k)) := ⟨π ≫ X ↘ Spec (.of k)⟩
    classIntersectionNumber k (Iₚ).blowup (pullback π a * (Iₚ).blowupExceptionalClass ^ m)
        (pullback π b * (Iₚ).blowupExceptionalClass ^ n) =
      classIntersectionNumber k X a b - m * n := by
  let : (Iₚ).blowup.Over (Spec (.of k)) := ⟨π ≫ X ↘ Spec (.of k)⟩
  let : (π).IsOver (Spec (.of k)) := ⟨rfl⟩
  have : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 _
  have : IsRegularLocalRing (X.presheaf.stalk p) :=
    isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of k)) p
  have hdim := ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
    (X ↘ Spec (.of k)) 2).mp inferInstance).2 p hp
  simpa only [(X ↘ Spec (.of k)).residueDegree_eq_one_of_isClosed hp, Nat.cast_one, mul_one] using
    classIntersectionNumber_pointBlowup k hp hdim a b m n

/-- The point-blowup pairing under a projectivity assumption on the blowup itself. -/
theorem classIntersectionNumber_pointBlowup_of_projective_blowup
    (hp : IsClosed ({p} : Set X)) (a b : LineBundleClass X) (m n : ℤ) :
    letI : (Iₚ).blowup.Over (Spec (.of k)) := ⟨π ≫ X ↘ Spec (.of k)⟩
    (Iₚ).blowup.IsProjectiveOver k →
    classIntersectionNumber k (Iₚ).blowup (pullback π a * eₚ ^ m) (pullback π b * eₚ ^ n) =
      classIntersectionNumber k X a b - m * n := by
  let : (Iₚ).blowup.Over (Spec (.of k)) := ⟨π ≫ X ↘ Spec (.of k)⟩
  intro hproj
  have : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsRegular X := IsRegular.of_smooth (X ↘ Spec (.of k))
  have hdim := ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
    (X ↘ Spec (.of k)) 2).mp inferInstance).2 p hp
  have hE := isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint p hp hdim
  have := hE.isIntegral_subscheme
  have : (E).subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k (E).subschemeι
  have : RelativeDimensionLE 1 ((E).subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hE.topologicalKrullDim_subscheme.le
  have hrestriction (d : LineBundleClass X) :
      LineBundleClass.intersectionNumber k (E).subschemeι (pullback π d) = 0 := by
    rw [LineBundleClass.intersectionNumber_def, pullback_comp,
      pullback_exceptionalSubschemeι_comp_blowupToBase_eq_one Iₚ
        (Scheme.support_ker_fromSpecResidueField_of_isClosed hp), eulerDegree_one]
  have hself : LineBundleClass.intersectionNumber k (E).subschemeι eₚ = -1 :=
    intersectionNumber_exceptional_of_smoothSurface k p hp
  have htwist := classIntersectionNumber_mul_zpow_inv_mk_toInvertibleSheaf k
    (Iₚ).isEffectiveCartier_comap_blowupToBase hE.topologicalKrullDim_subscheme.le
  rw [htwist, classIntersectionNumber_comm (b := pullback π b)]
  rw [htwist, classIntersectionNumber_comm (b := pullback π a),
    classIntersectionNumber_pullback_pointBlowup p k hp hdim]
  simp only [LineBundleClass.intersectionNumber_mul_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral, hrestriction, hself]
  ring

/-- An effective Cartier divisor on a smooth integral projective surface has a Cartier
strict transform under a point blowup. Its self-intersection drops by the square
of its multiplicity at the center. -/
theorem classIntersectionNumber_self_strictTransform_pointBlowup [X.IsProjectiveOver k]
    [IsIntegral X]
    (hp : IsClosed ({p} : Set X)) {C : X.IdealSheafData} (hC : C.IsEffectiveCartier) :
    let I := (X.fromSpecResidueField p).ker
    let : I.blowup.Over (Spec (.of k)) := ⟨I.blowupToBase ≫ (X ↘ Spec (.of k))⟩
    ∃ hC' : (I.blowupMap C.subschemeι).ker.IsEffectiveCartier,
      Chow.classIntersectionNumber k I.blowup (LineBundleClass.mk hC'.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hC'.toInvertibleSheaf)⁻¹ =
        Chow.classIntersectionNumber k X (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹
          (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹ - ((C.stalkOrder p).toNat : ℤ) ^ 2 := by
  let f := X ↘ Spec (.of k)
  have : IsNoetherian X := isNoetherian_of_finiteType f
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have : IsRegular X := IsRegular.of_smooth f
  have hd := ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f 2).mp inferInstance).2 p hp
  let I := (X.fromSpecResidueField p).ker
  let : I.blowup.Over (Spec (.of k)) := ⟨I.blowupToBase ≫ f⟩
  let a := (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹
  let m : ℤ := (C.stalkOrder p).toNat
  let P (K : X.IdealSheafData) : Prop :=
    let : K.blowup.Over (Spec (.of k)) := ⟨K.blowupToBase ≫ f⟩
    Chow.classIntersectionNumber k K.blowup
      (pullback K.blowupToBase a * K.blowupExceptionalClass ^ (-m))
      (pullback K.blowupToBase a * K.blowupExceptionalClass ^ (-m)) =
      Chow.classIntersectionNumber k X a a - m ^ 2
  have hpair : P I := by
    simpa only [P, pow_two, neg_mul_neg] using
      Chow.classIntersectionNumber_pointBlowup_of_isAlgClosed p k hp a a (-m) (-m)
  have hcenter := X.ker_fromSpecResidueField_eq_vanishingIdeal p
  have hpair' := (congrArg P hcenter).mp hpair
  let Q (K : X.IdealSheafData) : Prop :=
    let : K.blowup.Over (Spec (.of k)) := ⟨K.blowupToBase ≫ f⟩
    ∃ hC' : (K.blowupMap C.subschemeι).ker.IsEffectiveCartier,
      Chow.classIntersectionNumber k K.blowup (LineBundleClass.mk hC'.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hC'.toInvertibleSheaf)⁻¹ = Chow.classIntersectionNumber k X a a - m ^ 2
  refine (congrArg Q hcenter).mpr ?_
  refine ⟨hC.strictTransform_pointBlowup hp hd, ?_⟩
  rw [hC.toLineBundleClass_strictTransform_pointBlowup hp hd]
  simpa only [P, a, m, zpow_neg, zpow_natCast, inv_pow] using! hpair'

local notation "Jₚ" =>
  vanishingIdeal (Closeds.mk (closure (Set.singleton p)) isClosed_closure)
local notation:max "twist[" a ", " m "]" =>
  (pullback (blowupToBase Jₚ) a * blowupExceptionalClass Jₚ ^ (m : ℤ))

/-- Twisting the pullbacks of `a` and `K` by `mE` and `E` changes the difference
`a² - a · K` by `m(1-m)`. Projectivity is required only on the base surface. -/
theorem sub_classIntersectionNumber_pointBlowup_exceptional_twist [X.IsProjectiveOver k]
    (hp : IsClosed ({p} : Set X)) (a K : LineBundleClass X) (m : ℤ) :
    letI : (Jₚ).blowup.Over (Spec (.of k)) := ⟨(Jₚ).blowupToBase ≫ X ↘ Spec (.of k)⟩
    classIntersectionNumber k (Jₚ).blowup twist[a, m] twist[a, m] -
      classIntersectionNumber k (Jₚ).blowup twist[a, m] twist[K, 1] =
      m * (1 - m) + (classIntersectionNumber k X a a - classIntersectionNumber k X a K) := by
  let : (Jₚ).blowup.Over (Spec (.of k)) := ⟨(Jₚ).blowupToBase ≫ X ↘ Spec (.of k)⟩
  have hinv (c : LineBundleClass X) (r : ℤ) : (twist[c, r])⁻¹ = twist[c⁻¹, -r] := by
    simp only [mul_inv_rev, pullback_inv, zpow_neg]
    exact mul_comm _ _
  have hmul (c d : LineBundleClass X) (r s : ℤ) :
      twist[c, r] * twist[d, s] = twist[c * d, r + s] := by
    simp only [pullback_mul, zpow_add]
    ac_rfl
  simp only [classIntersectionNumber_eq, hinv, hmul,
    eulerCharBelow_pointBlowup_exceptional_twist_vanishingIdeal p k hp]
  -- Each product of consecutive integers is even, so the halves add exactly.
  have half (r : ℤ) : 2 * (r * (1 - r) / 2) = r * (1 - r) := by
    have heq : r * (1 - r) = -(r * (r - 1)) := by ring
    have hdiv : 2 ∣ r * (1 - r) := heq ▸ dvd_neg.mpr (Int.even_mul_pred_self r).two_dvd
    omega
  have hpoly : (-m + -m) * (1 - (-m + -m)) - -m * (1 - -m) +
      (-1) * (1 - (-1)) - (-m + -1) * (1 - (-m + -1)) = 2 * (m * (1 - m)) := by ring
  have hm := half (-m)
  have hmm := half (-m + -m)
  have h₁ := half (-1)
  have hm₁ := half (-m + -1)
  omega

end TauCeti.AlgebraicGeometry.Chow

namespace AlgebraicGeometry.Scheme.Hom

open LineBundleClass

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
variable [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
variable [Y.IsProjectiveOver k] [SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k))]

local notation "S" => Spec (CommRingCat.of k)

/-- The intersection formula in pullback and exceptional coordinates, transported
to the source of a specified closed-point blowdown. -/
theorem classIntersectionNumber_pointBlowdown (f : X ⟶ Y) [f.IsOver S]
    {p : Y} (hp : IsClosed ({p} : Set Y)) (e : X ≅ (Y.fromSpecResidueField p).ker.blowup)
    (he : e.hom ≫ (Y.fromSpecResidueField p).ker.blowupToBase = f)
    {E : X.IdealSheafData} (hE : E.IsEffectiveCartier)
    (hF : (Y.fromSpecResidueField p).ker.comap f = E)
    (a b : LineBundleClass Y) (m n : ℤ) :
    let c := (LineBundleClass.mk hE.toInvertibleSheaf)⁻¹
    Chow.classIntersectionNumber k X (pullback f a * c ^ m) (pullback f b * c ^ n) =
      Chow.classIntersectionNumber k Y a b - m * n := by
  let I := (Y.fromSpecResidueField p).ker
  let : I.blowup.Over S := ⟨I.blowupToBase ≫ (Y ↘ S)⟩
  let : e.hom.IsOver S := ⟨by
    -- The blowup carries the structure morphism obtained from its projection.
    change e.hom ≫ I.blowupToBase ≫ (Y ↘ S) = _
    rw [← Category.assoc, he, comp_over]⟩
  let : IsNoetherian Y := isNoetherian_of_finiteType (Y ↘ S)
  have hIe : (I.comap I.blowupToBase).comap e.hom = E := by
    rw [← comap_comp, he, hF]
  have hc := I.pullback_blowupExceptionalClass_of_comap_eq e.hom hE hIe
  have h := Chow.classIntersectionNumber_pointBlowup_of_isAlgClosed p k hp a b m n
  rw [← Chow.classIntersectionNumber_pullback_of_isIso k e.hom] at h
  dsimp only [I] at hc
  simpa only [pullback_mul, pullback_zpow, hc,
    pullback_comp, he] using h

end AlgebraicGeometry.Scheme.Hom
