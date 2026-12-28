/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Stability

/-! # Transport of index stability along an intertwining equivalence -/

public section

open LinearMap Module

namespace Submodule

variable {ι Λ Δ K M N : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {P : ι → Submodule K M} {Q : ι → Submodule K N}
    {A : Λ → Module.End K M} {B : Δ → Module.End K N}

/-- Transport index stability to a module with at least the transported
operators. Extra operators only reduce the family of invariant subspaces.
Neither ambient diagonal needs a separate finiteness assumption. -/
theorem IsIndexStable.of_equiv (h : IsIndexStable A P) (e : M ≃ₗ[K] N)
    (hp : ∀ i, (Q i).comap e.toLinearMap = P i)
    (ha : ∀ l, ∃ d, Function.Semiconj e (A l) (B d)) : IsIndexStable B Q := by
  rw [isIndexStable_iff] at h ⊢
  intro S hs ht hS
  let T := S.comap e.toLinearMap
  have he : T.map e.toLinearMap = S := map_comap_eq_of_surjective e.surjective _
  have hb : T ≠ ⊥ := fun h₀ ↦ hs (he.symm.trans (by rw [h₀, map_bot]))
  have hu : T ≠ ⊤ := fun h₁ ↦ ht (he.symm.trans (by
    rw [h₁, map_top, range_eq_top.mpr e.surjective]))
  obtain ⟨hk, hc, hi⟩ := h T hb hu fun l x hx ↦ by
    obtain ⟨d, hd⟩ := ha l
    change e (A l x) ∈ S
    rw [hd x]
    exact hS d hx
  let g : T ≃ₗ[K] S := e.ofSubmodule' S
  let U := fun i ↦ (P i).comap T.subtype
  have hq (i) : (Q i).comap S.subtype = (U i).comap g.symm.toLinearMap := by
    ext x
    change (x : N) ∈ Q i ↔ e.symm (x : N) ∈ P i
    rw [← hp, mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  let D (V : ι → Submodule K S) := LinearMap.pi fun i ↦ (V i).mkQ
  let C (V : ι → Submodule K S) :=
    FiniteDimensional K ((∀ i, S ⧸ V i) ⧸ LinearMap.range (D V))
  let test (V : ι → Submodule K S) :=
    FiniteDimensional K (ker (D V)) ∧ C V ∧ (D V).index ≤ 0
  rw [diagonalIndex_def]
  change test (fun i ↦ (Q i).comap S.subtype)
  rw [funext hq]
  refine ⟨finiteDimensional_ker_pi_mkQ_comap U g.symm.injective, ?_, ?_⟩
  · have hm := finiteDimensional_coker_pi_mkQ_map U (g := g.toLinearMap) g.surjective
    change C (fun i ↦ (U i).comap g.symm.toLinearMap)
    rw [← funext (fun i ↦ (U i).map_equiv_eq_comap_symm g)]
    exact hm
  · exact (index_pi_mkQ_comap_equiv U g.symm).trans_le (by
      rw [diagonalIndex_def] at hi
      exact hi)

end Submodule
