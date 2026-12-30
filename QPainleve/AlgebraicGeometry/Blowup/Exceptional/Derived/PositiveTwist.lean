/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Exceptional.Derived.Filtration
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.VectorBundle
public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Twist

/-! # Adding the exceptional divisor to a pulled-back vector bundle -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

open DerivedCategory

universe u v w

open CategoryTheory.MonoidalCategory

open AlgebraicGeometry.Scheme.IdealSheafData

namespace QPainleve

variable {X : Scheme.{u}} {p : X}

local notation "Iₚ" => Scheme.Hom.ker (Scheme.fromSpecResidueField X p)
local notation "Y" => blowup Iₚ
local notation "π" => blowupToBase Iₚ
variable [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} (X.fromSpecResidueField p).ker.blowup.Modules]

local notation "Rπ" => (Scheme.Hom.totalDirectImage π)
local notation "S" => (singleFunctor (Scheme.Modules Y) 0)

local notation "hE" => (Scheme.IdealSheafData.isEffectiveCartier_comap_blowupToBase Iₚ)
local notation "P" => (Scheme.Modules.pullback π)

/-- The canonical inclusion of the pullback of a vector bundle into its
positive exceptional twist becomes invertible after derived direct image.
This step requires only regularity of dimension two at the closed center. -/
theorem isIso_totalDirectImage_map_toPositiveTwist_pointBlowup
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (V : FiniteLocallyFreeSheaf X) :
    IsIso ((Rπ).map ((S).map ((hE).toPositiveTwist ((P).obj V.obj)))) := by
  let L := (hE).toInvertibleSheaf.dual
  have hL : LineBundleClass.mk L =
      LineBundleClass.pullback π 1 * (Iₚ).blowupExceptionalClass ^ (1 : ℤ) := by
    rw [LineBundleClass.pullback_one, one_mul, zpow_one, blowupExceptionalClass_def,
      LineBundleClass.inv_mk]
  have := (isIso_totalDirectImage_map_tensor_exceptional_ideal_iff hp hdim 1 1 L hL).mpr rfl
  rw [IsEffectiveCartier.toPositiveTwist_eq_whiskerLeft_tensorSheafι, Functor.map_comp,
    Functor.map_comp,
    isIso_comp_left_iff]
  refine (π).isIso_totalDirectImage_map_pullback_whiskerLeft V _ ?_
  rwa [tensorSheafι_def, Functor.map_comp, Functor.map_comp, isIso_comp_left_iff,
    Functor.map_comp, Functor.map_comp, isIso_comp_right_iff]

end QPainleve
