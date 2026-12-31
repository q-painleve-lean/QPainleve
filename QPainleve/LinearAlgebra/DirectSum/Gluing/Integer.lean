/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Injective
public import QPainleve.LinearAlgebra.DirectSum.Gluing.Interval
public import QPainleve.LinearAlgebra.DirectSum.Gluing.Step

/-!
# Gluing along the integer line

The edge at `i` maps to vertices `i` and `i + 1`. Its image is precisely
the intersection across that cut. When the outward maps are injective,
adding a vertex to either end of an interval contributes the quotient
of that vertex by the image of the intervening edge.
-/

public noncomputable section

open Set
open LinearMap (mem_range_self range_comp_le_range)

namespace QPainleve.DirectSum.Gluing

variable {R : Type*} [Ring R]
    (H : ℤ → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    {K : ℤ → Type*} [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    (l : ∀ i, K i →ₗ[R] H i) (r : ∀ i, K i →ₗ[R] H (i + 1))

local notation "P" => vertexSpan H id (· + 1) l r
local notation "ι" => vertex H id (· + 1) l r
local notation "ε" => edge H id (· + 1) l r

/-- Subsets of opposite tails containing the two endpoints share precisely
the intervening edge. -/
theorem vertexSpan_inf_vertexSpan_eq_range_edge {i : ℤ} {S T : Set ℤ}
    (hs : S ⊆ Iic i) (ht : T ⊆ Ici (i + 1)) (hi : i ∈ S) (hj : i + 1 ∈ T) :
    P S ⊓ P T = (ε i).range := by
  have hc : Ici (i + 1) = (Iic i)ᶜ := by
    ext j
    simp [Int.add_one_le_iff]
  have he : cutSpan H id (· + 1) l r (Iic i) = (ε i).range := by
    refine le_antisymm ?_ (range_edge_le_cutSpan H id (· + 1) l r _ (by simp))
    rw [cutSpan_le_iff]
    intro j hj
    simp only [mem_Iic, id_eq] at hj
    have : j = i := by omega
    subst j
    exact le_rfl
  rw [hc] at ht
  refine (vertexSpan_inf_vertexSpan_eq_cutSpan H id (· + 1) l r _ hs ht ?_).trans he
  rw [he]
  refine le_inf ?_ ?_
  · rw [edge_eq_vertex_comp_left]
    exact (range_comp_le_range _ _).trans (range_vertex_le_vertexSpan H id (· + 1) l r hi)
  · rw [edge_eq_vertex_comp_right]
    exact (range_comp_le_range _ _).trans (range_vertex_le_vertexSpan H id (· + 1) l r hj)

/-- Opposite tails separated by one step share exactly the intervening edge. -/
theorem vertexSpan_Iic_inf_Ici_add_one (i : ℤ) :
    P (Iic i) ⊓ P (Ici (i + 1)) = (ε i).range := by
  exact vertexSpan_inf_vertexSpan_eq_range_edge H l r (Subset.refl _) (Subset.refl _)
    self_mem_Iic self_mem_Ici

/-- The vertex of index `i` meets any part of the upper tail containing its
neighbour in the image of the edge at `i`. -/
theorem range_vertex_inf_vertexSpan_right {i : ℤ} {S : Set ℤ} (hs : S ⊆ Ici (i + 1))
    (hi : i + 1 ∈ S) : (ι i).range ⊓ P S = (ε i).range := by
  rw [← vertexSpan_singleton]
  exact vertexSpan_inf_vertexSpan_eq_range_edge H l r (singleton_subset_iff.mpr self_mem_Iic)
    hs (mem_singleton i) hi

/-- The analogous formula for a vertex adjoining the lower tail. -/
theorem range_vertex_inf_vertexSpan_left {i : ℤ} {S : Set ℤ} (hs : S ⊆ Iic i)
    (hi : i ∈ S) : (ι (i + 1)).range ⊓ P S = (ε i).range := by
  rw [inf_comm, ← vertexSpan_singleton]
  exact vertexSpan_inf_vertexSpan_eq_range_edge H l r hs (singleton_subset_iff.mpr self_mem_Ici)
    hi (mem_singleton _)

/-- A vertex embeds when the endpoint maps pointing away from it are injective. -/
theorem vertex_injective_int (i : ℤ) (hl : ∀ j < i, Function.Injective (l j))
    (hr : ∀ j ≥ i, Function.Injective (r j)) : Function.Injective (ι i) :=
  vertex_injective_of_outward H id (· + 1) l r (fun j ↦ lt_add_one j) i Function.injective_id.injOn
    (add_left_injective 1).injOn hl (fun j hj ↦ hr j (Int.lt_add_one_iff.mp hj))

private theorem comap_eq_range_sup_ker {M N L : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
    {f : M →ₗ[R] N} {g : L →ₗ[R] M} {U : Submodule R N}
    (h : f.range ⊓ U = (f.comp g).range) : U.comap f = g.range ⊔ f.ker := by
  rw [← Submodule.comap_map_eq, ← LinearMap.range_comp, ← h, Submodule.comap_inf,
    LinearMap.range_le_iff_comap.mp le_rfl, top_inf_eq]

variable {i : ℤ} {S : Set ℤ}

/-- Before assuming injectivity, the inverse image of the right span also
contains the kernel of the vertex map. -/
theorem comap_vertexSpan_right (hs : S ⊆ Ici (i + 1)) (hi : i + 1 ∈ S) :
    (P S).comap (ι i) = (l i).range ⊔ (ι i).ker := by
  apply comap_eq_range_sup_ker
  rw [range_vertex_inf_vertexSpan_right H l r hs hi, edge_eq_vertex_comp_left]
  rfl

/-- Pulling back the left span gives the right edge image plus the vertex kernel. -/
theorem comap_vertexSpan_left (hs : S ⊆ Iic i) (hi : i ∈ S) :
    (P S).comap (ι (i + 1)) = (r i).range ⊔ (ι (i + 1)).ker := by
  apply comap_eq_range_sup_ker
  rw [range_vertex_inf_vertexSpan_left H l r hs hi, edge_eq_vertex_comp_right]

/-- Adding the left endpoint contributes the left cokernel of the joining edge. -/
def quotientLeftEquivVertexSpanInsert (hk : (ι i).ker ≤ (l i).range)
    (hs : S ⊆ Ici (i + 1)) (hi : i + 1 ∈ S) :
    (H i ⧸ (l i).range) ≃ₗ[R] (P (insert i S)).Subquotient (P S) :=
  quotientEquivVertexSpanInsert H id (· + 1) l r S i (by
    rw [comap_vertexSpan_right H l r hs hi, sup_eq_left.mpr hk])

/-- Adding the right endpoint contributes the right cokernel of the joining edge. -/
def quotientRightEquivVertexSpanInsert (hk : (ι (i + 1)).ker ≤ (r i).range)
    (hs : S ⊆ Iic i) (hi : i ∈ S) :
    (H (i + 1) ⧸ (r i).range) ≃ₗ[R] (P (insert (i + 1) S)).Subquotient (P S) :=
  quotientEquivVertexSpanInsert H id (· + 1) l r S (i + 1) (by
    rw [comap_vertexSpan_left H l r hs hi, sup_eq_left.mpr hk])

@[simp] theorem quotientLeftEquivVertexSpanInsert_mk
    (hk : (ι i).ker ≤ (l i).range) (hs : S ⊆ Ici (i + 1)) (hi : i + 1 ∈ S)
    (x : H i) :
    quotientLeftEquivVertexSpanInsert H l r hk hs hi (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨ι i x, range_vertex_le_vertexSpan H id (· + 1) l r
        (Set.mem_insert i S) (mem_range_self _ _)⟩ : P (insert i S)) :=
  quotientEquivVertexSpanInsert_mk _ _ _ _ _ _ _ _ _

@[simp] theorem quotientRightEquivVertexSpanInsert_mk
    (hk : (ι (i + 1)).ker ≤ (r i).range) (hs : S ⊆ Iic i) (hi : i ∈ S)
    (x : H (i + 1)) :
    quotientRightEquivVertexSpanInsert H l r hk hs hi (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨ι (i + 1) x, range_vertex_le_vertexSpan H id (· + 1) l r
        (Set.mem_insert (i + 1) S) (mem_range_self _ _)⟩ : P (insert (i + 1) S)) :=
  quotientEquivVertexSpanInsert_mk _ _ _ _ _ _ _ _ _

end QPainleve.DirectSum.Gluing
