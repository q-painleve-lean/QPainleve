/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Cut

/-! # Presentations of a gluing by a family of submodules

The vertices may be abstract copies. It is enough that the two maps from
each edge give the same ambient vector and hit the whole intersection.
There is no need to identify the edge modules with the intersections.
-/

public noncomputable section

open Submodule LinearMap

namespace QPainleve.DirectSum.Gluing

variable {ι E R M : Type*} [DecidableEq ι] [DecidableEq E] [Ring R]
    [AddCommGroup M] [Module R M] (H : ι → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    {K : E → Type*} [∀ j, AddCommGroup (K j)] [∀ j, Module R (K j)]
    (s t : E → ι) (l : ∀ j, K j →ₗ[R] H (s j)) (r : ∀ j, K j →ₗ[R] H (t j))
    (A : ι → Submodule R M) (f : ∀ i, H i ≃ₗ[R] A i)
    (hf : ∀ j x, (f (s j) (l j x)).val = (f (t j) (r j x)).val)
    (hc : ∀ j, ∀ y ∈ A (s j) ⊓ A (t j), ∃ x, (f (s j) (l j x)).val = y)

local notation "V" => (fun i ↦ (A i : Type _))
local notation "L" => (fun j ↦ Submodule.inclusion (inf_le_left : A (s j) ⊓ A (t j) ≤ A (s j)))
local notation "D" => (fun j ↦ Submodule.inclusion (inf_le_right : A (s j) ⊓ A (t j) ≤ A (t j)))
local notation "v" => vertex H s t l r
local notation "w" => vertex V s t L D

/-- Replace the vertex modules by their images and the edge modules
by the intersections, even if an edge parametrization has a kernel. -/
def equivOfSubmodules : Gluing H s t l r ≃ₗ[R] Gluing V s t L D :=
  LinearEquiv.ofLinearMap
    (lift H s t l r (fun i ↦ (w i).comp (f i).toLinearMap) (by
      intro j x
      let z : ↥(A (s j) ⊓ A (t j)) :=
        ⟨_, (f (s j) (l j x)).property, (hf j x).symm ▸ (f (t j) (r j x)).property⟩
      have hz : D j z = f (t j) (r j x) := Subtype.ext (hf j x)
      exact (vertex_left_eq_vertex_right V s t L D j z).trans (congrArg (w (t j)) hz)))
    (lift V s t L D (fun i ↦ (v i).comp (f i).symm.toLinearMap) (by
      intro j y
      obtain ⟨x, hx⟩ := hc j y y.property
      have hs : (f (s j)).symm (L j y) = l j x :=
        (f (s j)).symm_apply_eq.mpr (Subtype.ext hx.symm)
      have ht : (f (t j)).symm (D j y) = r j x :=
        (f (t j)).symm_apply_eq.mpr (Subtype.ext (hx.symm.trans (hf j x)))
      simp only [comp_apply, LinearEquiv.coe_toLinearMap, hs, ht]
      exact vertex_left_eq_vertex_right H s t l r j x))
    (by
      apply Gluing.hom_ext
      intro i x
      erw [comp_apply, lift_vertex, comp_apply, lift_vertex, comp_apply]
      exact congrArg (w i) ((f i).apply_symm_apply x))
    (by
      apply Gluing.hom_ext
      intro i x
      erw [comp_apply, lift_vertex, comp_apply, lift_vertex, comp_apply]
      exact congrArg (v i) ((f i).symm_apply_apply x))

local notation "e" => equivOfSubmodules H s t l r A f hf hc

@[simp] theorem equivOfSubmodules_vertex (i : ι) (x : H i) :
    e (v i x) = w i (f i x) := by
  exact lift_vertex H s t l r _ _ i x

@[simp] theorem equivOfSubmodules_symm_vertex (i : ι) (x : A i) :
    (e).symm (w i x) = v i ((f i).symm x) := by
  rw [LinearEquiv.symm_apply_eq, equivOfSubmodules_vertex, LinearEquiv.apply_symm_apply]

/-- Changing the presentation preserves the span of every set of vertices. -/
theorem map_equivOfSubmodules_vertexSpan (S : Set ι) :
    (vertexSpan H s t l r S).map (e).toLinearMap = vertexSpan V s t L D S := by
  have he (i : ι) : (e).toLinearMap.comp (v i) = (w i).comp (f i).toLinearMap :=
    LinearMap.ext (equivOfSubmodules_vertex H s t l r A f hf hc i)
  rw [map_vertexSpan, vertexSpan_def]
  simp only [he,
    range_comp_of_range_eq_top _ (LinearEquiv.range _)]

/-- The two gluing presentations also identify the image of each edge. -/
theorem map_equivOfSubmodules_range_edge (j : E) :
    (edge H s t l r j).range.map (e).toLinearMap = (edge V s t L D j).range := by
  rw [← range_comp]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨⟨_, (f (s j) (l j y)).property, (hf j y).symm ▸ (f (t j) (r j y)).property⟩, ?_⟩
    rw [edge_apply, comp_apply, edge_apply, LinearEquiv.coe_toLinearMap, equivOfSubmodules_vertex]
    rfl
  · rintro ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hc j y y.property
    refine ⟨z, ?_⟩
    rw [comp_apply, edge_apply, LinearEquiv.coe_toLinearMap, equivOfSubmodules_vertex, edge_apply]
    exact congrArg (w (s j)) (Subtype.ext hz)

end QPainleve.DirectSum.Gluing
