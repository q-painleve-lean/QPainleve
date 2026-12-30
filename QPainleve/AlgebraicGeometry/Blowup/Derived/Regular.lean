/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Derived.Detection
public import QPainleve.AlgebraicGeometry.IdealSheaf.RegularPair

/-! # The two-block test for blowups in codimension two -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent
open TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
  {I : X.IdealSheafData} [HasDerivedCategory.{w} I.blowup.Modules]

local notation "π" => (Scheme.IdealSheafData.blowupToBase I)
local notation "EL" => (Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf
  (Scheme.IdealSheafData.isEffectiveCartier_comap_blowupToBase I))

/-- On a blowup with a regular center of codimension two, a quasi-coherent
complex is zero precisely when both its direct image and that of its
twist by the exceptional ideal are zero. -/
theorem IsLocallyRegular.isZero_iff_isZero_totalDirectImage_blowupToBase_and_twist
    (hI : I.IsLocallyRegular 2) {K : DerivedCategory I.blowup.Modules} (hK : DQCoh I.blowup K) :
    IsZero K ↔ IsZero ((π).totalDirectImage.obj K) ∧
      IsZero ((π).totalDirectImage.obj ((derivedTensorRight EL).obj K)) :=
  I.isZero_iff_isZero_totalDirectImage_blowupToBase_and_twist_of_locally_span_pair
    hI.exists_span_pair hK

end AlgebraicGeometry.Scheme.IdealSheafData
