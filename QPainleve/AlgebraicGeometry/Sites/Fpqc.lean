/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! # Finite subfamilies of fpqc covers of a quasi-compact scheme

On each member of a finite affine open cover one can refine a covering
sieve to a finite flat affine cover. Taking the union of the corresponding
indices avoids any quasi-separatedness assumption on the original scheme.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} {J : Type*} {S : J → Scheme.{u}} (p : ∀ j, S j ⟶ X)
    (hp : Sieve.ofArrows S p ∈ fpqcTopology X)

/-- A covering sieve on a quasi-compact scheme contains a finite flat
cover by affines. The individual arrows of the sieve may be nonflat. -/
theorem exists_finite_flat_affineCover_of_mem_fpqcTopology [CompactSpace X]
    {R : Sieve X} (H : R ∈ fpqcTopology X) :
    ∃ 𝒱 : AffineCover.{u} (@Flat) X, Finite 𝒱.I₀ ∧ ∀ i, R (𝒱.cover.f i) := by
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at H
  obtain ⟨Q, hQ, hle⟩ := H
  let P : MorphismProperty Scheme.{u} := @Flat
  obtain ⟨𝒲, rfl⟩ :=
    (Precoverage.mem_iff_exists_zeroHypercover (J := propQCPrecoverage P)).mp hQ
  let 𝒰 : Scheme.Cover.{u} (propQCPrecoverage P) X := 𝒲.restrictIndexOfSmall
  have : IsZariskiLocalAtSource P :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  have : MorphismProperty.RespectsLeft P @IsOpenImmersion :=
    IsZariskiLocalAtSource.respectsLeft_isOpenImmersion
  obtain ⟨𝒱, φ, h𝒱, -⟩ := QuasiCompactCover.exists_hom.{u} (P := P) 𝒰.forgetQc
  refine ⟨𝒱, h𝒱, fun i ↦ ?_⟩
  have H := hle _ _ (Presieve.ofArrows.mk
    (Precoverage.ZeroHypercover.Small.restrictFun.{u} 𝒲 (φ.s₀ i)))
  have hg := R.downward_closed
    (show R (𝒰.forgetQc.f (φ.s₀ i)) from H) (φ.h₀ i)
  rwa [φ.w₀] at hg

/-- Over a quasi-compact scheme one may refine an fpqc sieve by a finite flat
family of affine schemes that itself generates a covering sieve. -/
theorem exists_affine_refinement_of_mem_fpqcTopology [CompactSpace X]
    {R : Sieve X} (H : R ∈ fpqcTopology X) :
    ∃ (I : Type u) (T : I → Scheme.{u}) (g : ∀ i, T i ⟶ X), Finite I ∧
      (∀ i, IsAffine (T i)) ∧ (∀ i, Flat (g i)) ∧ Sieve.ofArrows T g ∈ fpqcTopology X ∧
      ∀ i, R (g i) := by
  let 𝒰 := X.affineCover.finiteSubcover
  let P : MorphismProperty Scheme.{u} := @Flat
  have ref (i) : ∃ 𝒱 : AffineCover.{u} P (𝒰.X i), Finite 𝒱.I₀ ∧
      ∀ j, R (𝒱.cover.f j ≫ 𝒰.f i) :=
    exists_finite_flat_affineCover_of_mem_fpqcTopology (fpqcTopology.pullback_stable (𝒰.f i) H)
  choose 𝒱 h𝒱 h using ref
  refine ⟨Σ i, (𝒱 i).I₀, fun p ↦ (𝒱 p.1).cover.X p.2,
    fun p ↦ (𝒱 p.1).cover.f p.2 ≫ 𝒰.f p.1, inferInstance, ?_, ?_, ?_, fun p ↦ h p.1 p.2⟩
  · intro p
    change IsAffine (Spec ((𝒱 p.1).X p.2))
    infer_instance
  · intro p
    have : Flat ((𝒱 p.1).cover.f p.2) := (𝒱 p.1).map_prop p.2
    exact Flat.comp ((𝒱 p.1).cover.f p.2) (𝒰.f p.1)
  · have hc (i) : Sieve.ofArrows (𝒱 i).cover.X (𝒱 i).cover.f ∈ fpqcTopology (𝒰.X i) := by
      have : Finite (𝒱 i).I₀ := h𝒱 i
      exact Cover.mem_propQCTopology (𝒱 i).cover
    have hc' := fpqcTopology.bindOfArrows
      (zariskiTopology_le_fpqcTopology _ 𝒰.mem_grothendieckTopology) hc
    rw [Presieve.bindOfArrows_ofArrows] at hc'
    exact hc'

include hp

/-- A finite subfamily of the original arrows suffices after pullback to an affine scheme. -/
theorem exists_finset_pullback_of_isAffine [IsAffine Y] (f : Y ⟶ X) :
    ∃ t : Finset J, (Sieve.ofArrows (fun j : t ↦ S j) (fun j ↦ p j)).pullback f ∈
      fpqcTopology Y := by
  classical
  obtain ⟨I, T, a, hI, -, -, hc, h⟩ :=
    exists_affine_refinement_of_mem_fpqcTopology (fpqcTopology.pullback_stable f hp)
  choose idx g hg using fun i ↦ Sieve.ofArrows.exists (h i)
  refine ⟨(Set.finite_range idx).toFinset, fpqcTopology.superset_covering ?_ hc⟩
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  exact (Sieve.mem_ofArrows_iff _ _ _).mpr
    ⟨⟨idx i, by simp⟩, g i, hg i⟩

/-- On a quasi-compact scheme a family generating an fpqc covering sieve
has a finite subfamily that still generates a covering sieve. Even the
original arrows need not themselves be flat. -/
theorem exists_finset_of_mem_fpqcTopology [CompactSpace X] :
    ∃ t : Finset J, Sieve.ofArrows (fun j : t ↦ S j) (fun j ↦ p j) ∈ fpqcTopology X := by
  classical
  let 𝒰 := X.affineCover.finiteSubcover
  choose t ht using fun i ↦ exists_finset_pullback_of_isAffine p hp (𝒰.f i)
  let s := Finset.univ.biUnion t
  refine ⟨s, fpqcTopology.transitive
    (zariskiTopology_le_fpqcTopology _ 𝒰.mem_grothendieckTopology) _ ?_⟩
  intro T f hf
  obtain ⟨i, g, rfl⟩ := Sieve.ofArrows.exists hf
  rw [Sieve.pullback_comp]
  apply fpqcTopology.pullback_stable
  refine fpqcTopology.superset_covering (Sieve.pullback_monotone _ ?_) (ht i)
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨j⟩
  exact Sieve.ofArrows_mk (fun j : s ↦ S j) (fun j ↦ p j)
    ⟨j.val, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, j.property⟩⟩

end AlgebraicGeometry.Scheme
