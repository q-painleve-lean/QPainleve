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

include hp

/-- A finite subfamily of the original arrows suffices after pullback to an affine scheme. -/
theorem exists_finset_pullback_of_isAffine [IsAffine Y] (f : Y ⟶ X) :
    ∃ t : Finset J, (Sieve.ofArrows (fun j : t ↦ S j) (fun j ↦ p j)).pullback f ∈
      fpqcTopology Y := by
  classical
  have H := fpqcTopology.pullback_stable f hp
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at H
  obtain ⟨Q, hQ, hle⟩ := H
  let P : MorphismProperty Scheme.{u} := @Flat
  obtain ⟨𝒲, rfl⟩ :=
    (Precoverage.mem_iff_exists_zeroHypercover (J := propQCPrecoverage P)).mp hQ
  let 𝒰 : Scheme.Cover.{u} (propQCPrecoverage P) Y := 𝒲.restrictIndexOfSmall
  have : IsZariskiLocalAtSource P :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  have : MorphismProperty.RespectsLeft P @IsOpenImmersion :=
    IsZariskiLocalAtSource.respectsLeft_isOpenImmersion
  obtain ⟨𝒱, φ, h𝒱, -⟩ := QuasiCompactCover.exists_hom.{u} (P := P) 𝒰.forgetQc
  have : Finite 𝒱.cover.I₀ := h𝒱
  have h (i : 𝒱.cover.I₀) : Sieve.ofArrows S p (𝒱.cover.f i ≫ f) := by
    have H := hle _ _ (Presieve.ofArrows.mk
      (Precoverage.ZeroHypercover.Small.restrictFun.{u} 𝒲 (φ.s₀ i)))
    have hg := (Sieve.ofArrows S p).downward_closed
      (show Sieve.ofArrows S p (𝒰.forgetQc.f (φ.s₀ i) ≫ f) from H) (φ.h₀ i)
    rwa [← Category.assoc, φ.w₀] at hg
  choose idx g hg using fun i ↦ Sieve.ofArrows.exists (h i)
  refine ⟨(Set.finite_range idx).toFinset, fpqcTopology.superset_covering ?_
    (Cover.mem_propQCTopology 𝒱.cover)⟩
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
