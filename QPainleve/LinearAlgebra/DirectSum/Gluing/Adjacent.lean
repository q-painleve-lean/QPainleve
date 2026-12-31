/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Integer
import TauCeti.LinearAlgebra.CommonLift

/-! # Recovering the common edge from a pair of adjacent vertices -/

public section

open LinearMap
open Set (self_mem_Iic self_mem_Ici)

namespace QPainleve.DirectSum.Gluing

variable {R : Type*} [Ring R]
    (H : ℤ → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    {K : ℤ → Type*} [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    (l : ∀ i, K i →ₗ[R] H i) (r : ∀ i, K i →ₗ[R] H (i + 1))

local notation "ι" => vertex H _root_.id (· + 1) l r

variable (i : ℤ)

/-- Two elements at consecutive embedded vertices coincide in the gluing
exactly when they are the two images of a common edge element. -/
theorem vertex_eq_vertex_add_one_iff
    (hi : Function.Injective (ι i)) (hj : Function.Injective (ι (i + 1)))
    (x : H i) (y : H (i + 1)) :
    ι i x = ι (i + 1) y ↔ (x, y) ∈ range ((l i).prod (r i)) := by
  constructor
  · intro h
    have hm : ι i x ∈ (edge H _root_.id (· + 1) l r i).range := by
      rw [← vertexSpan_Iic_inf_Ici_add_one]
      exact ⟨range_vertex_le_vertexSpan H _root_.id (· + 1) l r self_mem_Iic (mem_range_self _ x),
        range_vertex_le_vertexSpan H _root_.id (· + 1) l r self_mem_Ici ⟨y, h.symm⟩⟩
    obtain ⟨z, hz⟩ := hm
    refine ⟨z, Prod.ext (hi ?_) (hj ?_)⟩
    · rw [edge_apply] at hz
      exact hz
    · rw [edge_eq_vertex_comp_right, comp_apply] at hz
      exact hz.trans h
  · rintro ⟨z, hz⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (l i z, r i z) = (x, y) from hz)
    exact vertex_left_eq_vertex_right H _root_.id (· + 1) l r i z

/-- With jointly injective legs, equality in the gluing is the pullback
condition for maps into the two adjacent vertices. -/
theorem existsUnique_comp_eq_iff_vertex_comp_eq
    (hi : Function.Injective (ι i)) (hj : Function.Injective (ι (i + 1)))
    (hlr : Function.Injective ((l i).prod (r i)))
    {E : Type*} [AddCommMonoid E] [Module R E] (f : E →ₗ[R] H i) (g : E →ₗ[R] H (i + 1)) :
    (∃! k : E →ₗ[R] K i, l i ∘ₗ k = f ∧ r i ∘ₗ k = g) ↔ ι i ∘ₗ f = ι (i + 1) ∘ₗ g := by
  rw [existsUnique_comp_eq_and_comp_eq_iff hlr, LinearMap.ext_iff]
  simp only [comp_apply, vertex_eq_vertex_add_one_iff H l r i hi hj]

variable {H l r} {S : Type*} [Ring S]
    {H' : ℤ → Type*} [∀ j, AddCommGroup (H' j)] [∀ j, Module S (H' j)]
    {K' : ℤ → Type*} [∀ j, AddCommGroup (K' j)] [∀ j, Module S (K' j)]
    {l' : ∀ j, K' j →ₗ[S] H' j} {r' : ∀ j, K' j →ₗ[S] H' (j + 1)}

local notation "ι'" => vertex H' _root_.id (· + 1) l' r'

/-- A map acting vertexwise preserves the left edge image as long as
the target vertex kernel lies in that image. -/
theorem mapsTo_range_of_vertex
    (g : Gluing H _root_.id (· + 1) l r → Gluing H' _root_.id (· + 1) l' r')
    (f : ∀ j, H j → H' j) (hg : ∀ j x, g (ι j x) = ι' j (f j x))
    (hi : (ι' i).ker ≤ (l' i).range) :
    Set.MapsTo (f i) (Set.range (l i)) (Set.range (l' i)) := by
  rintro _ ⟨x, rfl⟩
  have he := congrArg g (vertex_left_eq_vertex_right H _root_.id (· + 1) l r i x)
  simp only [hg, id_eq] at he
  have h := comap_vertexSpan_right H' l' r' (S := Set.Ici (i + 1)) le_rfl self_mem_Ici
  rw [sup_eq_left.mpr hi] at h
  change f i (l i x) ∈ (l' i).range
  rw [← h, Submodule.mem_comap, he]
  exact range_vertex_le_vertexSpan H' _root_.id (· + 1) l' r' self_mem_Ici
    (mem_range_self _ _)

end QPainleve.DirectSum.Gluing
