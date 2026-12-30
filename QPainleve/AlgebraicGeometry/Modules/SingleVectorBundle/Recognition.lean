/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Pullback
import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Flat
import TauCeti.Topology.Compactness.Compact

/-! # Recovering a line bundle from pointwise tests -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]

variable {K : DerivedCategory X.Modules} (n : ℤ)

/-- Local perfection and the residue rank test detect a single bundle on an affine neighborhood
inside any prescribed open. -/
theorem exists_isAffineOpen_isSingleVectorBundle_iff_exists_isPerfect_and_residueHomologyRank
    (r : ℕ) {U : X.Opens} {x : X} :
    (∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ U ∧
      letI := HasDerivedCategory.standard W.toScheme.Modules
      isSingleVectorBundle W.toScheme n r (W.ι.derivedRestrict.obj K)) ↔
      (∃ V : X.Opens, x ∈ V ∧ V ≤ U ∧
        letI := HasDerivedCategory.standard V.toScheme.Modules
        isPerfect V.toScheme (V.ι.derivedRestrict.obj K)) ∧
      ∀ i, residueHomologyRank K x i = if i = n then (r : Cardinal) else 0 := by
  constructor
  · rintro ⟨W, _, hw, hW, e⟩
    let := HasDerivedCategory.standard W.toScheme.Modules
    exact ⟨⟨W, hw, hW, isSingleVectorBundle.isPerfect e⟩,
      residueHomologyRank_of_mem_singleVectorBundleLocus
        ((mem_singleVectorBundleLocus_iff K n r).mpr ⟨W, hw, e⟩)⟩
  · rintro ⟨⟨W, hw, hWU, hp⟩, hr⟩
    have h := (mem_singleVectorBundleLocus_iff_exists_isPerfect_and_residueHomologyRank
      n r x (K := K)).mpr ⟨⟨W, hw, hp⟩, hr⟩
    let V := singleVectorBundleLocus K n r
    obtain ⟨W, hw, hy, hW⟩ :=
      exists_isAffineOpen_mem_and_subset (show x ∈ U ⊓ V from ⟨hWU hw, h⟩)
    let := HasDerivedCategory.standard W.toScheme.Modules
    refine ⟨W, hw, hy, hW.trans inf_le_left, ?_⟩
    rw [← le_singleVectorBundleLocus_iff]
    exact hW.trans inf_le_right

/-- For a locally perfect complex a rank-one derived fibre gives a line
on an affine neighborhood inside any prescribed open. The converse also holds. -/
theorem
  exists_isAffineOpen_iso_singleFunctor_invertibleSheaf_iff_exists_isPerfect_and_residueHomologyRank
    {U : X.Opens} {x : X} :
    (∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ U ∧
      letI := HasDerivedCategory.standard W.toScheme.Modules
      ∃ L : InvertibleSheaf W.toScheme, Nonempty (W.ι.derivedRestrict.obj K ≅
        (singleFunctor W.toScheme.Modules n).obj L.obj)) ↔
      (∃ V : X.Opens, x ∈ V ∧ V ≤ U ∧
        letI := HasDerivedCategory.standard V.toScheme.Modules
        isPerfect V.toScheme (V.ι.derivedRestrict.obj K)) ∧
      ∀ i, residueHomologyRank K x i = if i = n then 1 else 0 := by
  simpa only [isSingleVectorBundle_one_iff, Nat.cast_one] using
    exists_isAffineOpen_isSingleVectorBundle_iff_exists_isPerfect_and_residueHomologyRank
      (K := K) n 1 (U := U) (x := x)

/-- For a complex perfect near the image, a flat test map factors through the rank open
exactly when the pullback is a single bundle on its source. -/
theorem range_subset_singleVectorBundleLocus_iff_of_flat (r : ℕ)
    [HasDerivedCategory.{w} Y.Modules] (f : Y ⟶ X) [Flat f]
    (hK : ∀ y : Y, ∃ U : X.Opens, f y ∈ U ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      isPerfect U.toScheme (U.ι.derivedRestrict.obj K)) :
    Set.range f ⊆ singleVectorBundleLocus K n r ↔
      isSingleVectorBundle Y n r ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) := by
  rw [range_subset_singleVectorBundleLocus_iff n r f hK]
  exact (isSingleVectorBundle _ _ _).prop_iff_of_iso (f.derivedPullbackIsoOfFlat.app K)

/-- Closed points suffice for the rank test on a quasi-compact scheme. -/
theorem isSingleVectorBundle_iff_isPerfect_and_forall_isClosed_singleton
    [CompactSpace X] (r : ℕ) :
    isSingleVectorBundle X n r K ↔ isPerfect X K ∧
      ∀ x : X, IsClosed ({x} : Set X) →
        ∀ i, residueHomologyRank K x i = if i = n then (r : Cardinal) else 0 := by
  constructor
  · intro h
    refine ⟨h.isPerfect, fun x _ ↦ residueHomologyRank_of_mem_singleVectorBundleLocus ?_⟩
    rw [(singleVectorBundleLocus_eq_top_iff K n r).mpr h]
    exact TopologicalSpace.Opens.mem_top x
  rintro ⟨hK, h⟩
  rw [← singleVectorBundleLocus_eq_top_iff]
  simp only [← mem_singleVectorBundleLocus_iff_residueHomologyRank n r hK] at h
  exact top_unique (isCompact_univ.subset_of_isClosed_of_forall_isClosed_singleton
    isClosed_univ (singleVectorBundleLocus K n r).isOpen fun z _ hz ↦ h z hz)

/-- Over a quasi-compact flat test scheme only the images of closed points
of the source enter. The images need not be closed in the target. -/
theorem isSingleVectorBundle_mapDerivedCategory_pullback_iff_isPerfect_and_forall_isClosed_singleton
    (r : ℕ) [HasDerivedCategory.{w} Y.Modules] [CompactSpace Y] (f : Y ⟶ X) [Flat f] :
    isSingleVectorBundle Y n r ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) ↔
      isPerfect Y ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) ∧
      ∀ y : Y, IsClosed ({y} : Set Y) →
        ∀ i, residueHomologyRank K (f y) i = if i = n then (r : Cardinal) else 0 := by
  rw [isSingleVectorBundle_iff_isPerfect_and_forall_isClosed_singleton]
  simp only [residueHomologyRank_mapDerivedCategory_pullback]

end AlgebraicGeometry.Scheme.Modules
