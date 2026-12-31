/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Interval

/-! # Maps of gluings on the same vertices -/

public section

open Set QPainleve.DirectSum QPainleve.DirectSum.Gluing

namespace LinearMap

variable {R R' : Type*} [Ring R] [Ring R'] {σ : R →+* R'} [RingHomSurjective σ]
    {V E E' : Type*} [DecidableEq E] [DecidableEq E']
    {H H' : V → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    [∀ i, AddCommGroup (H' i)] [∀ i, Module R' (H' i)]
    {K : E → Type*} [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    {K' : E' → Type*} [∀ i, AddCommGroup (K' i)] [∀ i, Module R' (K' i)]
    {s t : E → V} {s' t' : E' → V}
    {l : ∀ i, K i →ₗ[R] H (s i)} {r : ∀ i, K i →ₗ[R] H (t i)}
    {l' : ∀ i, K' i →ₗ[R'] H' (s' i)} {r' : ∀ i, K' i →ₗ[R'] H' (t' i)}

local notation "ι" => vertex H s t l r
local notation "ι'" => vertex H' s' t' l' r'
local notation "P" => vertexSpan H s t l r
local notation "Q" => vertexSpan H' s' t' l' r'

/-- To preserve a span it suffices to send its individual vertices into
the corresponding target vertices. -/
theorem map_vertexSpan_le [DecidableEq V]
    (g : Gluing H s t l r →ₛₗ[σ] Gluing H' s' t' l' r') (S : Set V)
    (hg : ∀ i ∈ S, ∀ x, g (ι i x) ∈ (ι' i).range) :
    (P S).map g ≤ Q S := by
  rw [Submodule.map_le_iff_le_comap, vertexSpan_le_iff]
  rintro i hi _ ⟨x, rfl⟩
  exact range_vertex_le_vertexSpan H' s' t' l' r' hi (hg i hi x)

variable [LinearOrder V]

/-- If each target edge joins equal or consecutive vertices, preserving both
half-lines through a vertex forces its image into the corresponding vertex. -/
theorem map_range_vertex_le_of_map_Iic_le_of_map_Ici_le
    (g : Gluing H s t l r →ₛₗ[σ] Gluing H' s' t' l' r')
    (ht : ∀ e, s' e ⩿ t' e) (i : V)
    (hl : (P (Iic i)).map g ≤ Q (Iic i)) (hr : (P (Ici i)).map g ≤ Q (Ici i)) :
    (ι i).range.map g ≤ (ι' i).range := by
  have he := vertexSpan_Iic_inf_Ici H' s' t' l' r' ht (le_refl i)
  rw [Icc_self, vertexSpan_singleton] at he
  rw [← he]
  exact le_inf ((Submodule.map_mono (range_vertex_le_vertexSpan H s t l r self_mem_Iic)).trans hl)
    ((Submodule.map_mono (range_vertex_le_vertexSpan H s t l r self_mem_Ici)).trans hr)

end LinearMap
