/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Integer
public import QPainleve.RingTheory.Pure.Basic
import QPainleve.LinearAlgebra.DirectSum.Gluing.Interval
import QPainleve.RingTheory.Flat.Quotient
import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat

/-!
# Flat quotients and universal injectivity of interval inclusions

For an integer gluing, the quotient by an interval is flat over the base
if the outward maps have flat cokernels and those strictly beyond the
two boundary edges are injective.
This makes the interval inclusion pure without a splitting or a flatness
hypothesis on any vertex.
-/

public section

open Set

namespace QPainleve.DirectSum.Gluing

variable {A R : Type*} [Ring A] [CommRing R] [SMul R A]
    (H : ℤ → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module A (H i)]
    [∀ i, Module R (H i)] [∀ i, IsScalarTower R A (H i)]
    {K : ℤ → Type*} [∀ i, AddCommGroup (K i)] [∀ i, Module A (K i)]
    (l : ∀ i, K i →ₗ[A] H i) (r : ∀ i, K i →ₗ[A] H (i + 1))

local notation "P" => vertexSpan H id (· + 1) l r
local notation "ι" => vertex H id (· + 1) l r
local notation "W" => Gluing H id (· + 1) l r

/-- Flat left cokernels below the cut suffice when the left maps are injective
strictly before the boundary edge. -/
theorem flat_quotient_vertexSpan_Ici (a : ℤ) (hl : ∀ j < a - 1, Function.Injective (l j))
    (hf : ∀ i < a, Module.Flat R (H i ⧸ (l i).range)) :
    Module.Flat R ((W) ⧸ P (Ici a)) := by
  refine Submodule.flat_quotient_of_flat_grades (F := fun i ↦ P (Ici i))
    (fun _ _ h ↦ vertexSpan_mono H id (· + 1) l r (Ici_subset_Ici.mpr h)) ?_ ?_
  · refine top_unique ?_
    rw [← iSup_range_vertex H id (· + 1) l r]
    exact iSup_le fun i ↦ le_iSup_of_le i
      (range_vertex_le_vertexSpan H id (· + 1) l r self_mem_Ici)
  · intro i hi
    have := hf i hi
    have he : Ici i = insert i (Ici (i + 1)) := by
      simpa only [Order.pred_eq_sub_one, add_sub_cancel_right] using Order.Ici_pred (i + 1)
    rw [he]
    exact Module.Flat.of_linearEquiv ((quotientLeftEquivVertexSpanInsert H l r
      (i := i) (ker_vertex_le_range_left H id (· + 1) l r i (fun j _ ↦ lt_add_one j)
        Function.injective_id.injOn (fun j hj ↦ hl j (by change j < i at hj; omega)))
      Subset.rfl self_mem_Ici).symm.restrictScalars R)

/-- Flat right cokernels above the cut suffice when the right maps are injective
strictly after the boundary edge. -/
theorem flat_quotient_vertexSpan_Iic (b : ℤ) (hr : ∀ j > b, Function.Injective (r j))
    (hf : ∀ i ≥ b, Module.Flat R (H (i + 1) ⧸ (r i).range)) :
    Module.Flat R ((W) ⧸ P (Iic b)) := by
  suffices Module.Flat R ((W) ⧸ P (Iic (- -b))) by rwa [neg_neg] at this
  refine Submodule.flat_quotient_of_flat_grades (F := fun i ↦ P (Iic (-i))) (c := -b)
    (fun _ _ h ↦ vertexSpan_mono H id (· + 1) l r (Iic_subset_Iic.mpr (neg_le_neg h))) ?_ ?_
  · refine top_unique ?_
    rw [← iSup_range_vertex H id (· + 1) l r]
    refine iSup_le fun i ↦ le_iSup_of_le (-i) ?_
    rw [neg_neg]
    exact range_vertex_le_vertexSpan H id (· + 1) l r self_mem_Iic
  · intro i hi
    let j := -(i + 1)
    have hj : b ≤ j := by dsimp [j]; omega
    have := hf j hj
    have he : Iic (-i) = insert (j + 1) (Iic j) := by
      rw [show -i = j + 1 by dsimp [j]; omega]
      exact Order.Iic_succ j
    rw [he]
    exact Module.Flat.of_linearEquiv ((quotientRightEquivVertexSpanInsert H l r
      (i := j) (ker_vertex_le_range_right H id (· + 1) l r j (fun k _ ↦ lt_add_one k)
        (add_left_injective 1).injOn (fun k hk ↦ hr k (hj.trans_lt (lt_of_add_lt_add_right hk))))
      Subset.rfl self_mem_Iic).symm.restrictScalars R)

/-- The upper tail stays embedded after every base change. -/
theorem isPure_subtype_vertexSpan_Ici (a : ℤ) (hl : ∀ j < a - 1, Function.Injective (l j))
    (hf : ∀ i < a, Module.Flat R (H i ⧸ (l i).range)) :
    ((P (Ici a)).subtype.restrictScalars R).IsPure := by
  have := flat_quotient_vertexSpan_Ici H l r a hl hf
  exact Submodule.isPure_subtype_restrictScalars_of_flat_quotient _

/-- The lower tail stays embedded after every base change. -/
theorem isPure_subtype_vertexSpan_Iic (b : ℤ) (hr : ∀ j > b, Function.Injective (r j))
    (hf : ∀ i ≥ b, Module.Flat R (H (i + 1) ⧸ (r i).range)) :
    ((P (Iic b)).subtype.restrictScalars R).IsPure := by
  have := flat_quotient_vertexSpan_Iic H l r b hr hf
  exact Submodule.isPure_subtype_restrictScalars_of_flat_quotient _

section Interval

variable {a b : ℤ} (hab : a ≤ b)
    (hl : ∀ j < a - 1, Function.Injective (l j)) (hr : ∀ j > b, Function.Injective (r j))
    (hf : ∀ i < a, Module.Flat R (H i ⧸ (l i).range))
    (hg : ∀ i ≥ b, Module.Flat R (H (i + 1) ⧸ (r i).range))

include hab hl hr hf hg

/-- Only the outward quotients beyond the interval matter for flatness of its cokernel. -/
theorem flat_quotient_vertexSpan_Icc : Module.Flat R ((W) ⧸ P (Icc a b)) := by
  have := flat_quotient_vertexSpan_Ici H l r a hl hf
  have := flat_quotient_vertexSpan_Iic H l r b hr hg
  rw [← vertexSpan_Iic_inf_Ici H id (· + 1) l r (fun i ↦ (Order.covBy_succ i).wcovBy) hab]
  apply Submodule.flat_quotient_inf_of_sup_eq_top
  rw [← vertexSpan_union, Iic_union_Ici_of_le hab, vertexSpan_univ]

/-- Every such interval remains embedded after tensoring over the base. -/
theorem isPure_subtype_vertexSpan_Icc : ((P (Icc a b)).subtype.restrictScalars R).IsPure := by
  have := flat_quotient_vertexSpan_Icc H l r hab hl hr hf hg
  exact Submodule.isPure_subtype_restrictScalars_of_flat_quotient _

end Interval

/-- The cokernel of a vertex map is flat if the outward edge cokernels are flat. -/
theorem flat_quotient_range_vertex (i : ℤ)
    (hl : ∀ j < i - 1, Function.Injective (l j)) (hr : ∀ j > i, Function.Injective (r j))
    (hf : ∀ j < i, Module.Flat R (H j ⧸ (l j).range))
    (hg : ∀ j ≥ i, Module.Flat R (H (j + 1) ⧸ (r j).range)) :
    Module.Flat R ((W) ⧸ (ι i).range) := by
  rw [← vertexSpan_singleton H id (· + 1) l r i, ← Icc_self]
  exact flat_quotient_vertexSpan_Icc H l r (le_refl i) hl hr hf hg

variable (i : ℤ) (hl : ∀ j < i, Function.Injective (l j)) (hr : ∀ j ≥ i, Function.Injective (r j))
    (hf : ∀ j < i, Module.Flat R (H j ⧸ (l j).range))
    (hg : ∀ j ≥ i, Module.Flat R (H (j + 1) ⧸ (r j).range))

include hl hr hf hg

/-- A vertex remains embedded after arbitrary base change. -/
theorem isPure_vertex : ((ι i).restrictScalars R).IsPure := by
  have := flat_quotient_range_vertex H l r i (fun j hj ↦ hl j (by omega))
    (fun j hj ↦ hr j hj.le) hf hg
  exact LinearMap.isPure_of_exact_of_flat (g := (ι i).range.mkQ.restrictScalars R)
    (vertex_injective_int H l r i hl hr) (LinearMap.exact_map_mkQ_range (ι i))
    (ι i).range.mkQ_surjective

/-- A flat vertex and outward injections with flat cokernels make the whole gluing flat. -/
theorem flat_of_flat_vertex [Module.Flat R (H i)] : Module.Flat R (W) := by
  have := flat_quotient_range_vertex H l r i (fun j hj ↦ hl j (by omega))
    (fun j hj ↦ hr j hj.le) hf hg
  exact Function.Exact.flat_of_injective_of_surjective (f := (ι i).restrictScalars R)
    (g := (ι i).range.mkQ.restrictScalars R) (LinearMap.exact_map_mkQ_range (ι i))
    (vertex_injective_int H l r i hl hr) (ι i).range.mkQ_surjective

end QPainleve.DirectSum.Gluing
