/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Exceptional.Class
public import QPainleve.AlgebraicGeometry.Chow.SurfaceIntersection
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Blowup
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Multiplicity
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Isomorphism
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed

/-!
# The intersection pairing on a point blowup

Pullback along a point blowup preserves the Euler-characteristic pairing. The exceptional
curve is orthogonal to the pullback and has square `-1` over an algebraically closed field.
These are Tau Ceti's `classIntersectionNumber_pointBlowup` with residue degree one.
The square of a strict transform drops by the square of its multiplicity at the center.
The sign convention is that the positive exceptional class is the inverse of the class of
its ideal sheaf.

The intersection formulas are those of P. Hacking, *583C Lecture Notes (Compact Complex
Surfaces)*, Proposition 7.1.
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

open LineBundleClass

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]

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

/-- An effective Cartier divisor on a smooth integral projective surface has a Cartier
strict transform under a point blowup. Its self-intersection drops by the square
of its multiplicity at the center. -/
theorem classIntersectionNumber_self_strictTransform_pointBlowup [X.IsProjectiveOver k]
    (hp : IsClosed ({p} : Set X)) {C : X.IdealSheafData} (hC : C.IsEffectiveCartier) :
    let I := (X.fromSpecResidueField p).ker
    let : I.blowup.Over (Spec (.of k)) := ⟨I.blowupToBase ≫ (X ↘ Spec (.of k))⟩
    ∃ hC' : (I.blowupMap C.subschemeι).ker.IsEffectiveCartier,
      Chow.classIntersectionNumber k I.blowup (LineBundleClass.mk hC'.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hC'.toInvertibleSheaf)⁻¹ =
        Chow.classIntersectionNumber k X (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹
          (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹ - ((C.stalkOrder p).toNat : ℤ) ^ 2 := by
  intro I _
  let : I.blowupToBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 _
  have := isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of k)) p
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have hs := hC.comap_blowupToBase_ker_fromSpecResidueField_eq_pow_mul_ker_blowupMap hp
  refine ⟨hC.of_comap_blowupToBase_eq_pow_mul hs, ?_⟩
  have he := hC.pullback_mk_toInvertibleSheaf_eq_pow_mul hs
  have hS : (LineBundleClass.mk (hC.of_comap_blowupToBase_eq_pow_mul hs).toInvertibleSheaf)⁻¹ =
      pullback I.blowupToBase (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹ *
        I.blowupExceptionalClass ^ (-((C.stalkOrder p).toNat : ℤ)) := by
    rw [pullback_inv, he, blowupExceptionalClass_def, inv_zpow', neg_neg, zpow_natCast,
      mul_inv_rev, inv_mul_cancel_right]
  rw [hS, classIntersectionNumber_pointBlowup_of_isAlgClosed p k hp]
  ring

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
  have h (I : X.IdealSheafData) (hI : (X.fromSpecResidueField p).ker = I) (b : LineBundleClass X)
      (n : ℤ) :
      letI : I.blowup.Over (Spec (.of k)) := ⟨I.blowupToBase ≫ X ↘ Spec (.of k)⟩
      classIntersectionNumber k I.blowup
        (pullback I.blowupToBase a * I.blowupExceptionalClass ^ m)
        (pullback I.blowupToBase b * I.blowupExceptionalClass ^ n) =
      classIntersectionNumber k X a b - m * n := by
    subst hI
    exact classIntersectionNumber_pointBlowup_of_isAlgClosed p k hp a b m n
  have h' := h _ (X.ker_fromSpecResidueField_eq_vanishingIdeal p)
  refine (congrArg₂ (· - ·) (h' a m) (h' K 1)).trans ?_
  ring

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
  intro c
  subst he hF
  let I := (Y.fromSpecResidueField p).ker
  let : I.blowup.Over S := ⟨I.blowupToBase ≫ (Y ↘ S)⟩
  let : I.blowupToBase.IsOver S := ⟨rfl⟩
  let : e.hom.IsOver S := ⟨by
    -- The blowup carries the structure morphism obtained from its projection.
    change e.hom ≫ I.blowupToBase ≫ (Y ↘ S) = _
    rw [← Category.assoc, comp_over]⟩
  have hc : c = pullback e.hom I.blowupExceptionalClass := by
    have h := I.isEffectiveCartier_comap_blowupToBase
    have hcomp := I.comap_comp e.hom I.blowupToBase
    rw [blowupExceptionalClass_def, pullback_inv, h.pullback_mk_toInvertibleSheaf (hcomp ▸ hE)]
    exact congrArg Inv.inv (LineBundleClass.mk_toInvertibleSheaf_congr _ _ hcomp)
  rw [hc, ← pullback_comp, ← pullback_comp, ← pullback_zpow, ← pullback_zpow, ← pullback_mul,
    ← pullback_mul, Chow.classIntersectionNumber_pullback_of_isIso]
  exact Chow.classIntersectionNumber_pointBlowup_of_isAlgClosed p k hp a b m n

end AlgebraicGeometry.Scheme.Hom
