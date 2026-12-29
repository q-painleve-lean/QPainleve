/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Containment

/-!
# Shrinking the base to put a complex inside an affine chart

The support of a perfect complex is closed even when its individual
cohomology sheaves are not of finite type. We use this to shrink on the
base. If the fibre support fits in an affine open over an affine base
neighborhood, both opens can be shrunk together, keeping both affine.
-/

public noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe u w w' w''

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    {K L : DerivedCategory X.Modules}

variable {S T Z : Scheme.{u}} (f : X ⟶ S)

/-- The points of the base over which the cohomology support lies in `U`. -/
def cohomologySupportInside (K : DerivedCategory X.Modules) (U : X.Opens) : Set S :=
  Set.kernImage f (cohomologySupport K \ U)ᶜ

/-- Express support containment as the kernel image of the complement of the bad locus. -/
theorem cohomologySupportInside_def (K : DerivedCategory X.Modules) (U : X.Opens) :
    cohomologySupportInside f K U = Set.kernImage f (cohomologySupport K \ U)ᶜ := (rfl)

theorem subset_cohomologySupportInside_iff (V : Set S) (U : X.Opens) :
    V ⊆ cohomologySupportInside f K U ↔ f ⁻¹' V ∩ cohomologySupport K ⊆ U := by
  rw [cohomologySupportInside, Set.subset_kernImage_iff]
  simp [Set.subset_def, and_imp]

@[simp] theorem mem_cohomologySupportInside {s : S} {U : X.Opens} :
    s ∈ cohomologySupportInside f K U ↔ f ⁻¹' {s} ∩ cohomologySupport K ⊆ U := by
  rw [← Set.singleton_subset_iff, subset_cohomologySupportInside_iff]

@[simp] theorem cohomologySupportInside_singleFunctor (i : ℤ) (M : X.Modules) (U : X.Opens) :
    cohomologySupportInside f ((singleFunctor X.Modules i).obj M) U = M.supportInside f U := by
  ext s
  rw [mem_cohomologySupportInside, cohomologySupport_singleFunctor, mem_supportInside]

/-- The excluded base points are the image of the part of the support outside the chart. -/
theorem cohomologySupportInside_eq_compl_image (K : DerivedCategory X.Modules) (U : X.Opens) :
    cohomologySupportInside f K U = (f '' (cohomologySupport K \ U))ᶜ := Set.kernImage_compl

/-- It suffices to have a closed map on a model of the underlying support. -/
theorem isOpen_cohomologySupportInside_of_range (i : Z ⟶ X)
    (hi : Set.range i = cohomologySupport K) (hc : IsClosedMap (i ≫ f)) (U : X.Opens) :
    IsOpen (cohomologySupportInside f K U) := by
  have he : cohomologySupportInside f K U = Set.kernImage (i ≫ f) (i ⁻¹ᵁ U) := by
    ext s
    rw [mem_cohomologySupportInside, ← hi, ← Set.image_preimage_eq_inter_range,
      Set.image_subset_iff]
    rfl
  rw [he]
  exact isClosedMap_iff_kernImage.mp hc (i ⁻¹ᵁ U).isOpen

/-- For a closed map it suffices that the total support be closed. -/
theorem isOpen_cohomologySupportInside (hf : IsClosedMap f) (hK : IsClosed (cohomologySupport K))
    (U : X.Opens) :
    IsOpen (cohomologySupportInside f K U) := by
  rw [cohomologySupportInside_eq_compl_image]
  exact (hf _ (hK.sdiff U.isOpen)).isOpen_compl

/-- Open base change pulls back the comparison locus. -/
theorem cohomologySupportInside_derivedRestrict [HasDerivedCategory.{w'} Y.Modules]
    {p : Y ⟶ X} [IsOpenImmersion p] {q : Y ⟶ T} {g : T ⟶ S} (H : IsPullback p q f g)
    (K : DerivedCategory X.Modules) (U : X.Opens) :
    cohomologySupportInside q (p.derivedRestrict.obj K) (p ⁻¹ᵁ U) =
      g ⁻¹' cohomologySupportInside f K U := by
  rw [cohomologySupportInside_eq_compl_image, cohomologySupportInside_eq_compl_image,
    cohomologySupport_derivedRestrict, Hom.coe_preimage, ← Set.preimage_sdiff,
    Scheme.image_preimage_eq_of_isPullback H, Set.preimage_compl]

/-- Simultaneous affine shrinking. Given an affine chart over an affine
neighborhood of `s` containing the whole fibre support, shrink the base
to a principal open. Its inverse image inside the chart remains affine
and contains all the support over the smaller base. -/
theorem exists_basicOpen_cohomologySupportInside
    {s : S} {V : S.Opens} (hV : IsAffineOpen V) (hs : s ∈ V)
    {U : X.Opens} (hU : IsAffineOpen U) (hUV : U ≤ f ⁻¹ᵁ V)
    (ho : IsOpen (cohomologySupportInside f K U))
    (hsU : s ∈ cohomologySupportInside f K U) :
    ∃ r : Γ(S, V), s ∈ S.basicOpen r ∧ IsAffineOpen (U ⊓ f ⁻¹ᵁ S.basicOpen r) ∧
      f ⁻¹' (S.basicOpen r : Set S) ∩ cohomologySupport K ⊆ U ⊓ f ⁻¹ᵁ S.basicOpen r := by
  let W : S.Opens := ⟨_, ho⟩
  obtain ⟨r, hr, hsr⟩ := hV.exists_basicOpen_le (V := W) ⟨s, hsU⟩ hs
  refine ⟨r, hsr, ?_, ?_⟩
  · rw [← Scheme.basicOpen_appLE f U V hUV]
    exact hU.basicOpen _
  · intro x hx
    exact ⟨(subset_cohomologySupportInside_iff f _ U).mp hr hx, hx.1⟩

/-- If the fibre support is concentrated at one point, one can work in
arbitrarily small affine charts of both the source and base. -/
theorem exists_affine_cohomologySupportInside_of_singleton
    (ho : ∀ U, IsOpen (cohomologySupportInside f K U))
    (x : X) (hx : f ⁻¹' {f x} ∩ cohomologySupport K ⊆ {x})
    {U : X.Opens} (hxU : x ∈ U) {V : S.Opens} (hxV : f x ∈ V) :
    ∃ (W : X.affineOpens) (B : S.affineOpens), x ∈ W.val ∧ W.val ≤ U ∧ B.val ≤ V ∧
      W.val ≤ f ⁻¹ᵁ B.val ∧ f ⁻¹' (B.val : Set S) ∩ cohomologySupport K ⊆ W.val := by
  obtain ⟨A, hA, hxA, hAV⟩ := exists_isAffineOpen_mem_and_subset hxV
  obtain ⟨W, hW, hxW, hWA⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ U ⊓ f ⁻¹ᵁ A from ⟨hxU, hxA⟩)
  have hs : f x ∈ cohomologySupportInside f K W :=
    (mem_cohomologySupportInside f).mpr (hx.trans (Set.singleton_subset_iff.mpr hxW))
  obtain ⟨r, hxr, hWr, hsub⟩ := exists_basicOpen_cohomologySupportInside f hA hxA
    hW (hWA.trans inf_le_right) (ho W) hs
  exact ⟨⟨_, hWr⟩, ⟨_, hA.basicOpen r⟩, ⟨hxW, hxr⟩, inf_le_left.trans (hWA.trans inf_le_left),
    (S.basicOpen_le r).trans hAV, inf_le_right, hsub⟩

end AlgebraicGeometry.Scheme.Modules
