/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Criterion
import TauCeti.Topology.Compactness.Compact

/-! # Recovering a line bundle from pointwise tests -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]

variable {K : DerivedCategory X.Modules} (hK : isPerfect X K) (n : ℤ)

include hK

/-- The residue rank test detects a single bundle on an affine neighborhood
inside any prescribed open. -/
theorem exists_isAffineOpen_isSingleVectorBundle_iff_residueHomologyRank (r : ℕ)
    {U : X.Opens} {x : X} (hx : x ∈ U) :
    (∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ U ∧
      letI := HasDerivedCategory.standard W.toScheme.Modules
      isSingleVectorBundle W.toScheme n r (W.ι.derivedRestrict.obj K)) ↔
      ∀ i, residueHomologyRank K x i = if i = n then (r : Cardinal) else 0 := by
  rw [← mem_singleVectorBundleLocus_iff_residueHomologyRank n r hK]
  constructor
  · rintro ⟨W, _, hw, _, e⟩
    exact (mem_singleVectorBundleLocus_iff K n r).mpr ⟨W, hw, e⟩
  · intro h
    let V := singleVectorBundleLocus K n r
    obtain ⟨W, hw, hy, hW⟩ :=
      exists_isAffineOpen_mem_and_subset (show x ∈ U ⊓ V from ⟨hx, h⟩)
    let := HasDerivedCategory.standard W.toScheme.Modules
    refine ⟨W, hw, hy, hW.trans inf_le_left, ?_⟩
    rw [← le_singleVectorBundleLocus_iff]
    exact hW.trans inf_le_right

/-- A rank-one derived fibre gives a line on some affine neighborhood
inside any prescribed open. Conversely, such a presentation tests the fibre. -/
theorem exists_isAffineOpen_iso_singleFunctor_invertibleSheaf_iff_residueHomologyRank
    {U : X.Opens} {x : X} (hx : x ∈ U) :
    (∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ U ∧
      letI := HasDerivedCategory.standard W.toScheme.Modules
      ∃ L : InvertibleSheaf W.toScheme, Nonempty (W.ι.derivedRestrict.obj K ≅
        (singleFunctor W.toScheme.Modules n).obj L.obj)) ↔
      ∀ i, residueHomologyRank K x i = if i = n then 1 else 0 := by
  simpa only [isSingleVectorBundle_one_iff, Nat.cast_one] using
    exists_isAffineOpen_isSingleVectorBundle_iff_residueHomologyRank hK n 1 hx

/-- A flat test map factors through the rank open exactly when the pullback
is a single bundle on its source. -/
theorem range_subset_singleVectorBundleLocus_iff_of_flat (r : ℕ)
    [HasDerivedCategory.{w} Y.Modules] (f : Y ⟶ X) [Flat f] :
    Set.range f ⊆ singleVectorBundleLocus K n r ↔
      isSingleVectorBundle Y n r ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) := by
  rw [← singleVectorBundleLocus_eq_top_iff, singleVectorBundleLocus_mapDerivedCategory_pullback
    n r hK f, Scheme.Hom.preimage_eq_top_iff_range_subset]

/-- Closed points suffice for the rank test on a quasi-compact scheme. -/
theorem isSingleVectorBundle_iff_forall_isClosed_singleton [CompactSpace X] (r : ℕ) :
    isSingleVectorBundle X n r K ↔ ∀ x : X, IsClosed ({x} : Set X) →
      ∀ i, residueHomologyRank K x i = if i = n then (r : Cardinal) else 0 := by
  rw [← singleVectorBundleLocus_eq_top_iff]
  simp only [← mem_singleVectorBundleLocus_iff_residueHomologyRank n r hK]
  exact ⟨fun h x _ ↦ by rw [h]; exact TopologicalSpace.Opens.mem_top x,
    fun h ↦ top_unique (isCompact_univ.subset_of_isClosed_of_forall_isClosed_singleton
      isClosed_univ (singleVectorBundleLocus K n r).isOpen fun z _ hz ↦ h z hz)⟩

/-- Over a quasi-compact flat test scheme only the images of closed points
of the source enter. The images need not be closed in the target. -/
theorem isSingleVectorBundle_mapDerivedCategory_pullback_iff_forall_isClosed_singleton (r : ℕ)
    [HasDerivedCategory.{w} Y.Modules] [CompactSpace Y] (f : Y ⟶ X) [Flat f] :
    isSingleVectorBundle Y n r ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) ↔
      ∀ y : Y, IsClosed ({y} : Set Y) →
        ∀ i, residueHomologyRank K (f y) i = if i = n then (r : Cardinal) else 0 := by
  rw [isSingleVectorBundle_iff_forall_isClosed_singleton
    (isPerfect_mapDerivedCategory_pullback hK f)]
  simp only [residueHomologyRank_mapDerivedCategory_pullback]

end AlgebraicGeometry.Scheme.Modules
