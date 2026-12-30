/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.TwoTwists.Chart
public import QPainleve.AlgebraicGeometry.Blowup.Exceptional.TwistingSheaf
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.ReesAlgebra

/-! # Two twists detect complexes on a blowup -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent
open TauCeti.AlgebraicGeometry

universe u v w w'

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
  (I : X.IdealSheafData) [HasDerivedCategory.{w} I.blowup.Modules]

local notation "π" => (Scheme.IdealSheafData.blowupToBase I)
local notation "EL" => (Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf
  (Scheme.IdealSheafData.isEffectiveCartier_comap_blowupToBase I))

/-- The two pushforwards detect vanishing over an affine open where the
center ideal admits two generators. -/
theorem isZero_derivedRestrict_preimage_blowupToBase_of_span_pair
    {U : X.Opens} (hU : IsAffineOpen U) {a b : Γ(X, U)}
    (hab : Ideal.span {a, b} = I.ideal ⟨U, hU⟩)
    [HasDerivedCategory.{w'} ((π) ⁻¹ᵁ U).toScheme.Modules]
    {K : DerivedCategory I.blowup.Modules} (hK : DQCoh I.blowup K)
    (h₀ : IsZero ((π).totalDirectImage.obj K))
    (h₁ : IsZero ((π).totalDirectImage.obj ((derivedTensorRight EL).obj K))) :
    IsZero (((π) ⁻¹ᵁ U).ι.derivedRestrict.obj K) := by
  let J := I.ideal ⟨U, hU⟩
  let M : InvertibleSheaf (Proj (reesAlgebra.grade J)) :=
    ⟨Proj.twistingSheaf (reesAlgebra.grade J) 1, isInvertible_twistingSheaf_reesAlgebra J 1⟩
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard (Proj (reesAlgebra.grade J)).Modules
  refine (π).isZero_derivedRestrict_preimage_of_affine_cover
    (I.isPullback_blowupChart hU) (L := EL) (M := M)
    ?_ hU ?_ (DQCoh.restrict (I.blowupChart hU) hK)
    (U.ι.derivedRestrict.map_isZero h₀) (U.ι.derivedRestrict.map_isZero h₁)
  · rw [IsEffectiveCartier.toInvertibleSheaf_obj]
    exact I.restrictExceptionalIdealIsoTwistingSheaf hU
  · exact J.exists_sections_affine_cover_twistingSheaf_reesAlgebra hab

end AlgebraicGeometry.Scheme.IdealSheafData
