/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Normal
public import QPainleve.AlgebraicGeometry.Blowup.Exceptional.Derived.Filtration
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField

/-! # Vanishing of the direct image of the exceptional normal line -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {p : X}
local notation "I" => vanishingIdeal (TopologicalSpace.Closeds.mk
  (closure (Singleton.singleton p : Set X)) isClosed_closure)
local notation "S" => singleFunctor (Scheme.Modules (blowup I)) 0

/-- The pushed-forward normal line of the exceptional divisor has zero derived
direct image over a closed point of local dimension two with regular local ring. -/
theorem isZero_totalDirectImage_normalPushforward_point
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    [HasDerivedCategory.{v} X.Modules] :
    ∀ [HasDerivedCategory.{w} (I).blowup.Modules], IsZero
      ((I).blowupToBase.totalDirectImage.obj
        ((S).obj (I).isEffectiveCartier_comap_blowupToBase.normalPushforward)) := by
  rw [← X.ker_fromSpecResidueField_eq_vanishingIdeal]
  intro _
  rw [IsEffectiveCartier.normalPushforward_def]
  let J := (X.fromSpecResidueField p).ker
  let L := J.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf.dual
  have hL : LineBundleClass.mk L =
      LineBundleClass.pullback J.blowupToBase 1 * J.blowupExceptionalClass ^ (1 : ℤ) := by
    rw [LineBundleClass.pullback_one, one_mul, zpow_one, blowupExceptionalClass_def,
      LineBundleClass.inv_mk]
  exact (hp.isZero_totalDirectImage_pointBlowup_exceptional_quotient_iff hdim 1 1 L hL).mpr rfl

end AlgebraicGeometry.Scheme.IdealSheafData
