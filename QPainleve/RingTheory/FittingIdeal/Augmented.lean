/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Prod.Scalar
public import QPainleve.RingTheory.FittingIdeal.Dual
public import QPainleve.RingTheory.FittingIdeal.Modulo
import TauCeti.LinearAlgebra.Dual.Rank

/-! # The minors of a row and a column augmented by scalar blocks -/

public section

open Module Submodule

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (c : R) {k : ℕ}

/-- The row minors are the smaller minors of f weighted by complementary powers. -/
theorem minorsIdeal_range_coprod_smul_id [Module.Finite R N] [Projective R N]
    (hk : ∀ p, k ≤ rankAtStalk (R := R) N p) :
    (range ((c • id).coprod f)).minorsIdeal k =
      ⨆ j : ℕ, (Ideal.span {c}) ^ j * (range f).minorsIdeal (k - j) := by
  rw [range_coprod_smul_id, minorsIdeal_sup_smul_top_eq_iSup _ _ hk]

/-- Column minors have the same formula, with a bound on the source rank.
For k equal to that rank this gives the ideal of Plücker coordinates. -/
theorem minorsIdeal_range_prod_smul_id [Module.Finite R M] [Projective R M]
    (hk : ∀ p, k ≤ rankAtStalk (R := R) M p) :
    (range (f.prod (c • id))).minorsIdeal k =
      ⨆ j : ℕ, (Ideal.span {c}) ^ j * (range f).minorsIdeal (k - j) := by
  have hd : ∀ p, k ≤ rankAtStalk (R := R) (Dual R M) p := by
    rw [TauCeti.Module.rankAtStalk_dual]
    exact hk
  rw [← minorsIdeal_range_dualMap, range_dualMap_prod_smul_id,
    minorsIdeal_sup_smul_top_eq_iSup _ _ hd]
  simp only [minorsIdeal_range_dualMap]

end LinearMap
