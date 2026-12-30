/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-! # Affine neighborhoods with lifts through an open immersion -/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Near `f z`, every test morphism lifts through the open immersion `f`
so that its composite with `p` lands in the prescribed neighborhood of `p z`. -/
theorem Scheme.Hom.exists_isAffineOpen_lift_of_isOpenImmersion
    {X Y Z : Scheme.{u}} (f : Z ⟶ X) [IsOpenImmersion f] (p : Z ⟶ Y)
    (z : Z) {V : Y.Opens} (hv : p z ∈ V) :
    ∃ W : X.Opens, f z ∈ W ∧ IsAffineOpen W ∧
      ∀ {T : Scheme.{u}} (q : T ⟶ X), Set.range q ⊆ W →
        ∃ g : T ⟶ Z, g ≫ f = q ∧ Set.range (g ≫ p) ⊆ V := by
  obtain ⟨W, hW, hz, hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show f z ∈ f ''ᵁ (p ⁻¹ᵁ V) from ⟨z, hv, rfl⟩)
  refine ⟨W, hz, hW, fun {T} q hq ↦ ?_⟩
  have hr : Set.range q ⊆ Set.range f := hq.trans (hsub.trans (Set.image_subset_range _ _))
  let g := IsOpenImmersion.lift f q hr
  have hg : g ≫ f = q := IsOpenImmersion.lift_fac f q hr
  refine ⟨g, hg, ?_⟩
  have hi : Set.range (g ≫ f) ⊆ f '' (p ⁻¹' V.carrier) := by
    rw [hg]
    exact hq.trans hsub
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.image_subset_image_iff f.isOpenEmbedding.injective] at hi
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Set.image_subset_iff]
  exact hi

/-- Lift test morphisms near a point of an affine open through its spectrum of sections,
with the composite landing in a given open of the target. -/
theorem IsAffineOpen.exists_isAffineOpen_lift_fromSpec
    {X Y : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (p : Spec Γ(X, U) ⟶ Y)
    {s : X} (hs : s ∈ U) {V : Y.Opens} (hv : p (hU.isoSpec.hom ⟨s, hs⟩) ∈ V) :
    ∃ W : X.Opens, s ∈ W ∧ IsAffineOpen W ∧
      ∀ {T : Scheme.{u}} (q : T ⟶ X), Set.range q ⊆ W →
        ∃ g : T ⟶ Spec Γ(X, U), g ≫ hU.fromSpec = q ∧ Set.range (g ≫ p) ⊆ V := by
  have h := hU.fromSpec.exists_isAffineOpen_lift_of_isOpenImmersion p _ hv
  have e : hU.fromSpec (hU.isoSpec.hom ⟨s, hs⟩) = s :=
    congrArg (fun k ↦ k ⟨s, hs⟩) hU.isoSpec_hom_fromSpec
  rw [e] at h
  exact h

end AlgebraicGeometry
