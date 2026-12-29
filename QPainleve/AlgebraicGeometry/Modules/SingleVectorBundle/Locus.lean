/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Basic

/-! # The largest open where a complex is a bundle in a prescribed degree -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry

universe u v w

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace DerivedCategory

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]

variable (K : DerivedCategory X.Modules) (n : ℤ) (r : ℕ)

/-- The union of the neighborhoods on which `K` is a rank `r` bundle in degree `n`. -/
def singleVectorBundleLocus : X.Opens where
  carrier := {x | ∃ U : X.Opens, x ∈ U ∧
    letI := HasDerivedCategory.standard U.toScheme.Modules
    isSingleVectorBundle U.toScheme n r (U.ι.derivedRestrict.obj K)}
  is_open' := by
    refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
    obtain ⟨U, hx, h⟩ := hx
    exact ⟨U, fun _ hy ↦ ⟨U, hy, h⟩, U.isOpen, hx⟩

/-- The underlying set of the bundle locus consists of points admitting a local presentation. -/
theorem singleVectorBundleLocus_def :
    (singleVectorBundleLocus K n r : Set X) =
      {x | ∃ U : X.Opens, x ∈ U ∧
        letI := HasDerivedCategory.standard U.toScheme.Modules
        isSingleVectorBundle U.toScheme n r (U.ι.derivedRestrict.obj K)} := (rfl)

theorem mem_singleVectorBundleLocus_iff {x : X} :
    x ∈ singleVectorBundleLocus K n r ↔
      ∃ U : X.Opens, x ∈ U ∧
        letI := HasDerivedCategory.standard U.toScheme.Modules
        isSingleVectorBundle U.toScheme n r (U.ι.derivedRestrict.obj K) := Iff.rfl

theorem singleVectorBundleLocus_eq_of_iso {L : DerivedCategory X.Modules} (e : K ≅ L) :
    singleVectorBundleLocus K n r = singleVectorBundleLocus L n r := by
  refine SetLike.ext fun x ↦ ?_
  rw [mem_singleVectorBundleLocus_iff, mem_singleVectorBundleLocus_iff]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ ?_
  let := HasDerivedCategory.standard U.toScheme.Modules
  exact (isSingleVectorBundle _ _ _).prop_iff_of_iso (U.ι.derivedRestrict.mapIso e)

/-- Local single-degree presentations yield a global presentation using
the cohomology sheaf, with no choice of gluing isomorphisms. -/
@[simp] theorem singleVectorBundleLocus_eq_top_iff :
    singleVectorBundleLocus K n r = ⊤ ↔ isSingleVectorBundle X n r K := by
  constructor
  · intro h
    choose U hx hu using fun x : X ↦ (mem_singleVectorBundleLocus_iff K n r).mp
      (show x ∈ singleVectorBundleLocus K n r by rw [h]; exact TopologicalSpace.Opens.mem_top x)
    have hU : iSup U = ⊤ := by
      exact top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
    let := fun x ↦ HasDerivedCategory.standard (U x).toScheme.Modules
    exact (isSingleVectorBundle_iff_of_iSup_eq_top K n r U hU).mpr hu
  · intro h
    refine top_unique fun x _ ↦ (mem_singleVectorBundleLocus_iff K n r).mpr
      ⟨⊤, TopologicalSpace.Opens.mem_top x, ?_⟩
    let := HasDerivedCategory.standard (⊤ : X.Opens).toScheme.Modules
    exact h.derivedRestrict _

variable [HasDerivedCategory.{w} Y.Modules] (j : Y ⟶ X) [IsOpenImmersion j]

/-- Any open immersion giving a bundle presentation lands in the locus. -/
private theorem range_subset_singleVectorBundleLocus
    (h : isSingleVectorBundle Y n r (j.derivedRestrict.obj K)) :
    Set.range j ⊆ singleVectorBundleLocus K n r := by
  intro x hx
  refine (mem_singleVectorBundleLocus_iff K n r).mpr ⟨j.opensRange, hx, ?_⟩
  let := HasDerivedCategory.standard j.opensRange.toScheme.Modules
  exact (isSingleVectorBundle _ _ _).prop_of_iso
    ((Scheme.Hom.derivedRestrictComp j.isoOpensRange.inv j _ j.isoOpensRange_inv_comp).app K)
    (h.derivedRestrict _)

/-- The largest such open commutes with arbitrary open restriction. -/
@[simp] theorem singleVectorBundleLocus_derivedRestrict :
    singleVectorBundleLocus (j.derivedRestrict.obj K) n r =
      j ⁻¹ᵁ singleVectorBundleLocus K n r := by
  refine SetLike.ext fun y ↦ ?_
  constructor
  · intro hy
    obtain ⟨W, hy, hW⟩ := (mem_singleVectorBundleLocus_iff _ _ _).mp hy
    let := HasDerivedCategory.standard W.toScheme.Modules
    exact range_subset_singleVectorBundleLocus K n r (W.ι ≫ j)
      ((isSingleVectorBundle _ _ _).prop_of_iso
        ((Scheme.Hom.derivedRestrictComp W.ι j _ rfl).app K) hW) ⟨⟨y, hy⟩, rfl⟩
  · intro hy
    obtain ⟨U, hy, hU⟩ := (mem_singleVectorBundleLocus_iff K n r (x := j y)).mp hy
    let := HasDerivedCategory.standard U.toScheme.Modules
    let := HasDerivedCategory.standard (j ⁻¹ᵁ U).toScheme.Modules
    refine (mem_singleVectorBundleLocus_iff _ _ _).mpr ⟨j ⁻¹ᵁ U, hy, ?_⟩
    exact (isSingleVectorBundle _ _ _).prop_of_iso
      (((Scheme.Hom.derivedRestrictComp (j ∣_ U) U.ι
        ((j ⁻¹ᵁ U).ι ≫ j) (by simp)).app K) ≪≫
        ((Scheme.Hom.derivedRestrictComp (j ⁻¹ᵁ U).ι j _ rfl).app K).symm)
      (isSingleVectorBundle.derivedRestrict hU _)

/-- An open immersion factors through the locus exactly when the restriction
admits a global presentation by a bundle in the specified degree. -/
theorem range_subset_singleVectorBundleLocus_iff :
    Set.range j ⊆ singleVectorBundleLocus K n r ↔
      isSingleVectorBundle Y n r (j.derivedRestrict.obj K) := by
  rw [← singleVectorBundleLocus_eq_top_iff, singleVectorBundleLocus_derivedRestrict,
    Scheme.Hom.preimage_eq_top_iff_range_subset]

/-- The bundle locus is the largest open on which the complex has the given form. -/
theorem le_singleVectorBundleLocus_iff (U : X.Opens) [HasDerivedCategory.{w} U.toScheme.Modules] :
    U ≤ singleVectorBundleLocus K n r ↔
      isSingleVectorBundle U.toScheme n r (U.ι.derivedRestrict.obj K) := by
  rw [← range_subset_singleVectorBundleLocus_iff, U.range_ι]
  rfl

end DerivedCategory
