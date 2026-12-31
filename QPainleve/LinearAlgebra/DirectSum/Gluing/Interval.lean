/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Cut

/-!
# Intersections of intervals in a gluing

When the vertices are linearly ordered and edges join consecutive vertices,
the submodules generated on overlapping intervals intersect in the submodule
generated on the overlap. In particular a pair of opposite tails recovers
every finite interval, even before proving injectivity of the vertex maps.
-/

public noncomputable section

open scoped DirectSum
open LinearMap

namespace DirectSum

variable {R : Type*} [Ring R] {V E : Type*} [LinearOrder V] [DecidableEq E]
    (H : V → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    {K : E → Type*} [∀ e, AddCommGroup (K e)] [∀ e, Module R (K e)]
    (s t : E → V) (l : ∀ e, K e →ₗ[R] H (s e)) (r : ∀ e, K e →ₗ[R] H (t e))

namespace Gluing

open Set

local notation "P" => vertexSpan H s t l r
local notation "ι" => vertex H s t l r
local notation "B" => cutSpan H s t l r

variable (h : ∀ e, s e ⩿ t e)

include h

/-- An edge crossing a principal lower set must start at its last vertex. -/
theorem cutSpan_Iic_le_range_vertex (b : V) : B (Iic b) ≤ (ι b).range := by
  rw [cutSpan_le_iff]
  intro e he
  simp only [mem_Iic] at he
  have hs : s e ≤ b := by
    by_contra hn
    exact he ⟨fun h' ↦ (hn h').elim, (h e).le.trans⟩
  have ht : b < t e := lt_of_not_ge fun ht ↦ he ⟨fun _ ↦ ht, fun _ ↦ hs⟩
  have hb : b = s e := ((h e).eq_or_eq hs ht.le).resolve_right ht.ne
  rw [hb]
  rintro _ ⟨x, rfl⟩
  rw [edge_apply]
  exact mem_range_self _ _

/-- Opposite tails meeting along an interval recover exactly its vertex span. -/
theorem vertexSpan_Iic_inf_Ici {a b : V} (hab : a ≤ b) :
    P (Iic b) ⊓ P (Ici a) = P (Icc a b) := by
  rw [← Iic_inter_Ici]
  apply vertexSpan_inf_vertexSpan_of_cutSpan_le
  exact (cutSpan_Iic_le_range_vertex H s t l r h b).trans
    (range_vertex_le_vertexSpan H s t l r ⟨le_rfl, hab⟩)

/-- The two tails meeting at one vertex intersect in its image. -/
theorem vertexSpan_Iic_inf_Ici_self (i : V) :
    P (Iic i) ⊓ P (Ici i) = (ι i).range := by
  rw [vertexSpan_Iic_inf_Ici H s t l r h le_rfl, Icc_self, vertexSpan_singleton]

/-- Spans on overlapping closed intervals intersect in the span on the overlap. -/
theorem vertexSpan_Icc_inf_Icc {a b c d : V} (hab : a ⊔ c ≤ b ⊓ d) :
    P (Icc a b) ⊓ P (Icc c d) = P (Icc (a ⊔ c) (b ⊓ d)) := by
  have hu : Monotone (fun i ↦ P (Iic i)) :=
    fun _ _ he ↦ vertexSpan_mono H s t l r (Iic_subset_Iic.mpr he)
  have hv : Antitone (fun i ↦ P (Ici i)) :=
    fun _ _ he ↦ vertexSpan_mono H s t l r (Ici_subset_Ici.mpr he)
  have h₁ : a ≤ b := le_sup_left.trans (hab.trans inf_le_left)
  have h₂ : c ≤ d := le_sup_right.trans (hab.trans inf_le_right)
  rw [← vertexSpan_Iic_inf_Ici H s t l r h h₁, ← vertexSpan_Iic_inf_Ici H s t l r h h₂,
    ← vertexSpan_Iic_inf_Ici H s t l r h hab, inf_inf_inf_comm, hu.map_inf, hv.map_sup]

end Gluing

end DirectSum
