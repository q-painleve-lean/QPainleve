/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Augmented
public import QPainleve.RingTheory.FittingIdeal.Rank
import TauCeti.LinearAlgebra.Dual.Rank

/-! # Full rank of an augmented row or column -/

public section

open Module Submodule Function

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (c : R) {k : ℕ}

/-- The augmented column has the same minors modulo c. -/
theorem minorsIdeal_range_prod_smul_id_sup (k : ℕ) :
    (range (f.prod (c • id))).minorsIdeal k ⊔ Ideal.span {c} =
      (range f).minorsIdeal k ⊔ Ideal.span {c} := by
  have hh (x : M) : (f.prod (c • id)) x - (inl R N M ∘ₗ f) x ∈
      (Ideal.span {c} : Ideal R) • (⊤ : Submodule R (N × M)) := by
    have he : (f.prod (c • id)) x - (inl R N M ∘ₗ f) x = c • ((0, x) : N × M) := by
      ext <;> simp
    rw [he]
    exact smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) mem_top
  rw [minorsIdeal_range_sup_eq _ _ hh, range_comp,
    minorsIdeal_map_of_leftInverse (ψ := fst R N M) (fun _ ↦ rfl)]

/-- At every size up to the source rank, the column has full minors
exactly when f does so modulo c. -/
theorem minorsIdeal_range_prod_smul_id_eq_top_iff [Module.Finite R M] [Projective R M]
    (hk : ∀ p, k ≤ rankAtStalk (R := R) M p) :
    (range (f.prod (c • id))).minorsIdeal k = ⊤ ↔
      (range f).minorsIdeal k ⊔ Ideal.span {c} = ⊤ := by
  have hd : ∀ p, k ≤ rankAtStalk (R := R) (Dual R M) p := by
    rw [TauCeti.Module.rankAtStalk_dual]
    exact hk
  rw [← minorsIdeal_range_dualMap, range_dualMap_prod_smul_id,
    minorsIdeal_sup_smul_top_eq_top_iff _ _ hd, minorsIdeal_range_dualMap]

variable [Projective R N]

/-- A surjective augmented row is detected by the target-size minors modulo c. -/
theorem surjective_coprod_smul_id_iff [Module.Finite R N]
    (hn : ∀ p, rankAtStalk (R := R) N p = k) :
    Surjective ((c • id).coprod f) ↔ (range f).minorsIdeal k ⊔ Ideal.span {c} = ⊤ := by
  rw [← minorsIdeal_range_eq_top_iff_surjective _ hn, range_coprod_smul_id,
    minorsIdeal_sup_smul_top_eq_top_iff _ _ (fun p ↦ (hn p).ge)]

/-- A split augmented column is detected by the source-size minors modulo c. -/
theorem exists_leftInverse_prod_smul_id_iff [Module.Finite R M] [Projective R M]
    (hm : ∀ p, rankAtStalk (R := R) M p = k) :
    (∃ g : N × M →ₗ[R] M, g ∘ₗ f.prod (c • id) = id) ↔
      (range f).minorsIdeal k ⊔ Ideal.span {c} = ⊤ := by
  rw [← minorsIdeal_range_eq_top_iff_exists_leftInverse _ hm,
    minorsIdeal_range_prod_smul_id_eq_top_iff _ _ (fun p ↦ (hm p).ge)]

end LinearMap
