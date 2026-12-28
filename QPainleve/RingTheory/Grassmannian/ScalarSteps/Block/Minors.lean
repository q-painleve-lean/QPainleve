/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Column
public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Minors
import QPainleve.RingTheory.FittingIdeal.BlockTriangular
import QPainleve.RingTheory.FittingIdeal.FullRank

/-! # The ideal of the exchange chart -/

public section

open LinearMap Submodule

namespace Module

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (a b : R) (C : W →ₗ[R] V)

local notation "T" => End.blockTriangular (a • (1 : End R V)) (b • (1 : End R W)) C

namespace Grassmannian

variable {r s : ℕ} [Module.Finite R V] [Projective R V] [Module.Finite R W] [Projective R W]
    (hv : ∀ p, rankAtStalk (R := R) V p = r) (hw : ∀ p, rankAtStalk (R := R) W p = s)

include hv hw

/-- The subbundle exchange criterion in a triangular chart is the unit
ideal test on the difference and the maximal minors of the block. The
difference may be a zero divisor. -/
theorem canExchange_blockTriangular_iff :
    CanExchange T a b r s ↔ (range C).minorsIdeal (min r s) ⊔ Ideal.span {b - a} = ⊤ := by
  constructor
  · intro h
    rw [← End.minorsIdeal_range_blockTriangular_sub_left_sup]
    exact h.minorsIdeal_sup_eq_top (fun p ↦ by
      rw [rankAtStalk_prod, Pi.add_apply, hv, hw, add_comm])
  · intro h
    rcases le_total r s with hr | hs
    · rw [min_eq_left hr, ← neg_sub a b, Ideal.span_singleton_neg,
        ← surjective_coprod_smul_id_iff C (a - b) hv] at h
      exact CanExchange.of_row a b C hw h r
    · rw [min_eq_right hs, ← exists_leftInverse_prod_smul_id_iff C (b - a) hw] at h
      obtain ⟨g, hg⟩ := h
      exact CanExchange.of_column a b C hv hw (g := g) (fun x ↦ DFunLike.congr_fun hg x)

end Grassmannian

end Module
