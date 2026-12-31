/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.AffineSubmodule.Restriction
import QPainleve.AlgebraicGeometry.Modules.AffineSubmodule.FiniteColength
import TauCeti.AlgebraicGeometry.Modules.Epi

/-! # Principal parts outside the support of a modification

Let `A ≤ U` be opens. It suffices that `A` contain the part over `U` of
a neighbourhood of the quotient support. Then the inclusion preserves
and reflects extendibility from `A` to `U`. If `U` is affine, the subsheaf
also realizes every principal part of the ambient sheaf.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData

variable {X : Scheme.{u}} {M : X.Modules} [M.IsQuasicoherent]
    (D : M.AffineSubmoduleData) {A U : X.Opens} (i : A ⟶ U)
    {W : X.Opens} (hi : W ⊓ U ≤ A) (h : closure D.quotient.stalkSupport ⊆ W)

include hi h in
/-- When the restriction to `A` sees the quotient over `U`, a section of the
subsheaf extends to `U` exactly when its image in the ambient module extends. -/
theorem mem_range_sectionsRestrictionLinear_iff (s : Γ(D.sheaf, A)) :
    s ∈ LinearMap.range (sectionsRestrictionLinear D.sheaf i) ↔
      D.ι.app A s ∈ LinearMap.range (sectionsRestrictionLinear M i) := by
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨D.ι.app U t, ?_⟩
    rw [sectionsRestrictionLinear_apply, sectionsRestrictionLinear_apply]
    exact (D.ι.naturality_apply i t).symm
  · rintro ⟨t, ht⟩
    rw [sectionsRestrictionLinear_apply] at ht
    have hm : t ∈ D.sections U := by
      rw [D.mem_sections_iff_map_mem_of_closure_stalkSupport_subset i hi h, ht,
        ← D.range_ι_appₗ]
      exact ⟨s, Hom.appₗ_apply _ _ _⟩
    refine ⟨D.sectionMk t hm, D.ι.app_injective_of_mono A ?_⟩
    rw [sectionsRestrictionLinear_apply, D.ι.naturality_apply, D.ι_app_sectionMk, ht]

include hi h in
/-- Every section on the smaller open is congruent modulo sections of
the subsheaf to the restriction of a section on the affine open. -/
theorem exists_sub_map_mem_sections (hU : IsAffineOpen U) (x : Γ(M, A)) :
    ∃ t : Γ(M, U), x - M.presheaf.map i.op t ∈ D.sections A := by
  have := D.quotient.isIso_map_of_inf_le_of_closure_stalkSupport_subset i hi h
  obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso (D.quotient.presheaf.map i.op)).surjective
    (D.π.app A x)
  obtain ⟨t, rfl⟩ := D.π.app_surjective_of_epi_of_isAffineOpen U hU y
  refine ⟨t, ?_⟩
  rw [← D.π_app_eq_zero_iff, map_sub, sub_eq_zero, D.π.naturality_apply i t]
  exact hy.symm

include hi h in
/-- The subsheaf realizes the full image of any additive principal parts
map that kills sections from the larger affine open. -/
theorem image_sections_eq_range (hU : IsAffineOpen U) {P : Type*} [AddMonoid P]
    {F : Type*} [FunLike F Γ(M, A) P] [AddMonoidHomClass F Γ(M, A) P]
    (f : F) (hf : ∀ t, f (M.presheaf.map i.op t) = 0) :
    f '' D.sections A = Set.range f := by
  refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨t, ht⟩ := D.exists_sub_map_mem_sections i hi h hU x
  refine ⟨_, ht, ?_⟩
  rw [← add_zero (f (_ - _)), ← hf t, ← map_add, sub_add_cancel]

/-- A finite-colength submodule on an affine chart realizes every principal
part modulo restrictions from a larger affine open. -/
theorem image_eq_range_of_isFiniteLength [JacobsonSpace X] (W : X.affineOpens)
    [QuasiCompact W.val.ι] (N : Submodule Γ(X, W) Γ(M, W))
    (hn : IsFiniteLength Γ(X, W) (Γ(M, W) ⧸ N)) (i : W.val ⟶ U) (hU : IsAffineOpen U)
    {P : Type*} [AddMonoid P] {F : Type*} [FunLike F Γ(M, W) P]
    [AddMonoidHomClass F Γ(M, W) P] (f : F) (hf : ∀ t, f (M.presheaf.map i.op t) = 0) :
    f '' N = Set.range f := by
  have h := (ofFiniteColength W N hn).image_sections_eq_range i inf_le_left
    (closure_stalkSupport_quotient_ofFiniteColength_subset W N hn) hU f hf
  rwa [sections_eq _ W, ofFiniteColength_submodule] at h

end AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData
