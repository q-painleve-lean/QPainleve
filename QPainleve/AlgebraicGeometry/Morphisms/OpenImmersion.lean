/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.CategoryTheory.Subobject.FactorThru

/-! # Open immersions and open covers -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X Y T : Scheme.{u}}

/-- Factorization through an open immersion is a condition on the image. -/
@[simp high] theorem IsOpenImmersion.mk_factors_iff (i : X ⟶ Y) [IsOpenImmersion i] (g : T ⟶ Y) :
    (Subobject.mk i).Factors g ↔ Set.range g ⊆ Set.range i := by
  change (∃ l : T ⟶ X, l ≫ i = g) ↔ _
  exact ⟨by rintro ⟨l, rfl⟩; exact Set.range_comp_subset_range l i,
    fun h ↦ ⟨IsOpenImmersion.lift _ _ h, IsOpenImmersion.lift_fac _ _ h⟩⟩

/-- The image criterion for the unique lift through an open immersion. -/
theorem IsOpenImmersion.existsUnique_lift_iff_range_subset (i : X ⟶ Y) [IsOpenImmersion i]
    (g : T ⟶ Y) : (∃! l : T ⟶ X, l ≫ i = g) ↔ Set.range g ⊆ Set.range i := by
  have h : Function.Injective (fun l : T ⟶ X ↦ l ≫ i) := fun _ _ e ↦ (cancel_mono i).mp e
  rw [← IsOpenImmersion.mk_factors_iff]
  exact h.existsUnique_iff_exists

/-- A map factors uniquely through an open subscheme exactly when its image lies there. -/
theorem Scheme.Opens.existsUnique_lift_iff_range_subset (U : Y.Opens) (g : T ⟶ Y) :
    (∃! l : T ⟶ U.toScheme, l ≫ U.ι = g) ↔ Set.range g ⊆ U := by
  rw [IsOpenImmersion.existsUnique_lift_iff_range_subset, U.range_ι]

/-- An open cover pulls back to an open cover in any choice of cartesian squares. -/
theorem Scheme.Hom.isOpenCover_opensRange_of_isPullback {S : Scheme.{u}} (f : X ⟶ S)
    {I : Type*} {T Y : I → Scheme.{u}}
    {g : ∀ i, T i ⟶ S} {p : ∀ i, Y i ⟶ X} {q : ∀ i, Y i ⟶ T i}
    [∀ i, IsOpenImmersion (g i)] [∀ i, IsOpenImmersion (p i)]
    (H : ∀ i, IsPullback (p i) (q i) f (g i))
    (hg : TopologicalSpace.IsOpenCover fun i ↦ (g i).opensRange) :
    TopologicalSpace.IsOpenCover fun i ↦ (p i).opensRange := by
  apply TopologicalSpace.IsOpenCover.mk
  simp_rw [← Scheme.preimage_opensRange_of_isPullback (H _).flip]
  exact f.iSup_preimage_eq_top hg

end AlgebraicGeometry
