/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.OpenBaseChange
public import QPainleve.AlgebraicGeometry.Modules.Restriction.Derived.Support

/-! # Computing a restricted total direct image on a chart containing the support -/

public section

open CategoryTheory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u v w v' w' t

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} S.Modules]
    (f : X ⟶ S) {U : S.Opens} [HasDerivedCategory.{v'} U.toScheme.Modules]
    {K : DerivedCategory X.Modules}

/-- The chart can omit any subset disjoint from the closure of the support,
including components that are not quasi-compact. -/
theorem isIso_restrictTotalDirectImageHom_app_of_closure_cohomologySupport_subset
    [HasDerivedCategory.{t} (f ⁻¹ᵁ U).toScheme.Modules]
    {Z : Scheme.{u}} [HasDerivedCategory.{w'} Z.Modules] {j : Z ⟶ X} [IsOpenImmersion j]
    {g : Z ⟶ U.toScheme} (a : Z ⟶ (f ⁻¹ᵁ U).toScheme) [IsOpenImmersion a]
    (hj : a ≫ (f ⁻¹ᵁ U).ι = j) (hg : a ≫ f ∣_ U = g)
    (h : f ⁻¹' (U : Set S) ∩ closure (cohomologySupport K) ⊆ Set.range j) :
    IsIso ((f.restrictTotalDirectImageHom a hj hg).app K) := by
  rw [isIso_restrictTotalDirectImageHom_app_iff]
  suffices h' : IsIso (a.derivedRestrictAdjunction.unit.app
      ((f ⁻¹ᵁ U).ι.derivedRestrict.obj K)) by infer_instance
  apply a.isIso_derivedRestrictAdjunction_unit_app_of_closure_cohomologySupport_subset
  rw [cohomologySupport_derivedRestrict]
  refine (closure_minimal (Set.preimage_mono subset_closure)
    (isClosed_closure.preimage (f ⁻¹ᵁ U).ι.continuous)).trans ?_
  intro x hx
  obtain ⟨z, hz⟩ := h ⟨x.property, hx⟩
  refine ⟨z, (f ⁻¹ᵁ U).ι.isOpenEmbedding.injective ?_⟩
  rwa [← Scheme.Hom.comp_apply, hj]

/-- Excision over a base open. Both the base and source opens can be chosen
independently, subject to containment of the supported part of the preimage. -/
theorem nonempty_iso_derivedRestrict_totalDirectImage_resLE
    {W : X.Opens} [HasDerivedCategory.{w'} W.toScheme.Modules] (e : W ≤ f ⁻¹ᵁ U)
    (h : f ⁻¹' (U : Set S) ∩ closure (cohomologySupport K) ⊆ W) :
    Nonempty (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K) ≅
      (f.resLE U W e).totalDirectImage.obj (W.ι.derivedRestrict.obj K)) := by
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  have he : X.homOfLE e ≫ f ∣_ U = f.resLE U W e := rfl
  have := f.isIso_restrictTotalDirectImageHom_app_of_closure_cohomologySupport_subset
    (X.homOfLE e) (X.homOfLE_ι e) he (K := K) (by rwa [W.range_ι])
  exact ⟨asIso ((f.restrictTotalDirectImageHom (X.homOfLE e) (X.homOfLE_ι e) he).app K)⟩

end AlgebraicGeometry.Scheme.Hom
