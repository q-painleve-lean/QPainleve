/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import QPainleve.Geometry.Toric.Algebraic.RegularChart
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Factorial
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Fan
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.RegularChart
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Separated

import QPainleve.Geometry.Toric.Algebraic.Surface.TwoDimensional

/-!
# Separatedness and smoothness of toric fan schemes over a ring

The chart of the intersection of two cones represents the overlap of their affine charts.
Its morphism to the product of the charts over the coefficient ring is a closed immersion.
The dual semigroups of the two cones generate the dual semigroup of their intersection.
The product charts cover the target of the diagonal, so the structure morphism of the fan scheme is
separated. Together with density of the torus, this allows morphisms into a fan scheme
to be compared on the dense torus of a reduced toric source.

A regular fan is smooth over its coefficient ring, with relative dimension the lattice rank.
This follows from the polynomial and Laurent coordinates on its affine charts.

The proof uses Tau Ceti's `Fan.dualSemigroup_inf_eq_sup` and `IsSeparated.of_openCover`,
the affine-cover criterion of the Stacks Project, Lemma 26.21.7.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace TauCeti.Toric.Fan

universe u

/-- The charts of a family of cones cover the fan scheme if every cone is a face of
a member of the family. -/
theorem exists_mem_range_affineChartι_of_forall_le (R : Type u) [CommRing R]
    {N : Type u} {V J : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} (Φ : Fan i) (C : J → Φ.cones) (hC : ∀ σ, ∃ j, σ ≤ C j)
    (x : Φ.finiteFanScheme R) : ∃ j, x ∈ Set.range (Φ.affineChartι R (C j)) := by
  obtain ⟨σ, y, rfl⟩ := Φ.exists_affineChartι_apply_eq R x
  obtain ⟨j, hj⟩ := hC σ
  let h := Φ.isFaceOf_of_le (C j).property σ.property hj
  exact ⟨j, faceAffineChartMap R Φ.lattice h y, by
    rw [← Scheme.Hom.comp_apply, Φ.faceAffineChartMap_comp_affineChartι R h]⟩

/-- The two-ray charts cover a complete regular fan of lattice rank two. -/
theorem exists_twoRayChart_apply_eq (R : Type u) [CommRing R] {N : Type u} {V : Type*}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i)
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (hdim : Module.finrank ℤ N = 2) (x : Φ.finiteFanScheme R) :
    ∃ (υ : Φ.cones) (_ : Nat.card (ToricRay υ.val) = 2)
      (y : affineChart R Φ.lattice υ.val), Φ.affineChartι R υ y = x := by
  let C := {υ : Φ.cones // Nat.card (ToricRay υ.val) = 2}
  have hC (σ : Φ.cones) : ∃ υ : C, σ ≤ υ.val := by
    obtain ⟨υ, hσυ, hυ⟩ := exists_le_cone_of_card_toricRay_eq_two hΦ hc hdim σ
    exact ⟨⟨υ, hυ⟩, hσυ⟩
  obtain ⟨υ, hy⟩ := Φ.exists_mem_range_affineChartι_of_forall_le R Subtype.val hC x
  exact ⟨υ.val, υ.property, hy⟩

/-- The charts of two cones intersect in the chart of their common face. -/
theorem range_affineChartι_inter (R : Type u) [CommRing R] {N : Type u} {V : Type*}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i) (σ τ : Φ.cones) :
    Set.range (Φ.affineChartι R σ) ∩ Set.range (Φ.affineChartι R τ) =
      Set.range (Φ.affineChartι R (σ ⊓ τ)) := by
  ext x
  constructor
  · rintro ⟨⟨y, rfl⟩, ⟨z, hz⟩⟩
    obtain ⟨w, hw, -⟩ := (Φ.affineChartι_apply_eq_affineChartι_apply_iff R y z).mp hz.symm
    exact ⟨w, by rw [← Φ.faceAffineChartMap_comp_affineChartι R
      (Φ.inf_isFaceOf_left σ.property τ.property), Scheme.Hom.comp_apply, hw]⟩
  · rintro ⟨w, rfl⟩
    constructor
    · rw [← Φ.faceAffineChartMap_comp_affineChartι R (τ := σ ⊓ τ) (σ := σ)
        (Φ.inf_isFaceOf_left σ.property τ.property), Scheme.Hom.comp_apply]
      exact Set.mem_range_self _
    · rw [← Φ.faceAffineChartMap_comp_affineChartι R (τ := σ ⊓ τ) (σ := τ)
        (Φ.inf_isFaceOf_right σ.property τ.property), Scheme.Hom.comp_apply]
      exact Set.mem_range_self _

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V}

/-- If every cone is a face of `σ`, its chart is the entire fan scheme. -/
theorem isIso_affineChartι_of_forall_le (A : Type u) [CommRing A]
    (Φ : Fan i) (σ : Φ.cones) (hσ : ∀ τ : Φ.cones, τ ≤ σ) :
    IsIso (Φ.affineChartι A σ) := by
  have hs : Function.Surjective (Φ.affineChartι A σ) := by
    intro x
    obtain ⟨_, hx⟩ := Φ.exists_mem_range_affineChartι_of_forall_le A (fun _ : Unit ↦ σ)
      (fun τ ↦ ⟨(), hσ τ⟩) x
    exact hx
  exact (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, ⟨hs⟩⟩

/-- The chart of the maximal cone identifies the scheme of its face fan. -/
theorem isIso_affineChartι_ofCone (A : Type u) [CommRing A] {σ : PointedCone ℝ V}
    (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    IsIso ((Fan.ofCone hi hσ).affineChartι A ⟨σ, (Fan.mem_ofCone_cones hi hσ).2 (.refl σ)⟩) :=
  (Fan.ofCone hi hσ).isIso_affineChartι_of_forall_le A _ fun τ ↦
    ((Fan.mem_ofCone_cones hi hσ).mp τ.property).le

variable (Φ : Fan i) (R : Type u) [CommRing R]

local notation "left[" σ "," τ "]" =>
  faceAffineChartMap R Φ.lattice (Φ.inf_isFaceOf_left (Subtype.property σ) (Subtype.property τ))
local notation "right[" σ "," τ "]" =>
  faceAffineChartMap R Φ.lattice (Φ.inf_isFaceOf_right (Subtype.property σ) (Subtype.property τ))

end TauCeti.Toric.Fan
