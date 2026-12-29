/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Derived.Detection
public import TauCeti.AlgebraicGeometry.IdealSheaf.Regular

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

omit [HasDerivedCategory X.Modules] [HasDerivedCategory I.blowup.Modules] in
/-- A regular immersion of codimension two has locally two-generated ideal. -/
theorem IsLocallyRegular.exists_span_pair (hI : I.IsLocallyRegular 2) (x : X) (hx : x ∈ I.support) :
    ∃ U : X.affineOpens, x ∈ U.val ∧ ∃ a b : Γ(X, U), Ideal.span {a, b} = I.ideal U := by
  obtain ⟨U, hxU, rs, hl, -, he⟩ := isLocallyRegular_iff.mp hI x hx
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
  exact ⟨U, hxU, a, b, (Ideal.ofList_pair a b).symm.trans he.symm⟩

/-- On a blowup with a regular center of codimension two, a quasi-coherent
complex is zero precisely when both its direct image and that of its
twist by the exceptional ideal are zero. -/
theorem IsLocallyRegular.isZero_iff_isZero_totalDirectImage_and_twist
    (hI : I.IsLocallyRegular 2) {K : DerivedCategory I.blowup.Modules} (hK : DQCoh I.blowup K) :
    IsZero K ↔ IsZero ((π).totalDirectImage.obj K) ∧
      IsZero ((π).totalDirectImage.obj ((derivedTensorRight EL).obj K)) :=
  I.isZero_iff_isZero_totalDirectImage_blowupToBase_and_twist_of_locally_span_pair
    hI.exists_span_pair hK

end AlgebraicGeometry.Scheme.IdealSheafData
