/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Grassmannian.ScalarSteps.BlockMinors
public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Presentation
public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Map
import QPainleve.RingTheory.FittingIdeal.BlockTriangular
import QPainleve.RingTheory.FittingIdeal.FullRank
import TauCeti.Algebra.Module.Projective.Complement

/-! # Determinantal tests for exchange without a chosen splitting -/

public section

open LinearMap Submodule
open scoped Module.Grassmannian

namespace Module

namespace Grassmannian.HasScalarSteps

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {r s : ℕ} {P : G(s, M; R)} {T : End R M} {a b : R} (hp : P.HasScalarSteps T a b)

private theorem complement_rank {Q : Submodule R M} (hQ : IsCompl P.toSubmodule Q) :
    Module.Finite R Q ∧ Projective R Q ∧ ∀ p, rankAtStalk (R := R) Q p = s := by
  let e := quotientEquivOfIsCompl _ _ hQ
  refine ⟨Module.Finite.equiv e, Module.Projective.of_equiv e, fun p ↦ ?_⟩
  rw [← rankAtStalk_eq_of_equiv e, P.rankAtStalk_eq]

include hp

/-- The gap and the minors of the block together give an intrinsic ideal,
independent of the choice of complement. -/
theorem minorsIdeal_block_sup
    {Q : Submodule R M} (hQ : IsCompl P.toSubmodule Q) (k : ℕ) :
    (range (hp.block Q)).minorsIdeal k ⊔ Ideal.span {b - a} =
      (range (T - a • 1)).minorsIdeal k ⊔ Ideal.span {b - a} := by
  rw [End.minorsIdeal_range_sub_scalar_congr _ (hp.semiconj_blockTriangular hQ),
    End.minorsIdeal_range_blockTriangular_sub_left_sup]

/-- The minors of the first shift are the weighted block minors in any
splitting. Only the quotient rank bounds the size in this formula. -/
theorem minorsIdeal_sub_eq_iSup {Q : Submodule R M} (hQ : IsCompl P.toSubmodule Q)
    {k : ℕ} (hk : k ≤ s) :
    (range (T - a • 1)).minorsIdeal k =
      ⨆ j : ℕ, Ideal.span {b - a} ^ j * (range (hp.block Q)).minorsIdeal (k - j) := by
  obtain ⟨hfin, hproj, hq⟩ := complement_rank hQ
  rw [End.minorsIdeal_range_sub_scalar_congr _ (hp.semiconj_blockTriangular hQ),
    End.range_blockTriangular_sub_left]
  exact minorsIdeal_range_prod_smul_id _ _ fun p ↦ hk.trans (hq p).ge

variable [Module.Finite R M] [Projective R M]
    (hd : ∀ p, rankAtStalk (R := R) M p = s + r)

include hd

/-- The two shifted images have identical determinantal ideals in all
sizes up to the smaller scalar factor, even on a nonreduced base. -/
theorem minorsIdeal_sub_eq {k : ℕ} (hk : k ≤ min r s) :
    (range (T - a • 1)).minorsIdeal k = (range (T - b • 1)).minorsIdeal k := by
  obtain ⟨Q, hQ⟩ := P.toSubmodule.isComplemented_of_projective_quotient
  obtain ⟨hfin, hproj, hq⟩ := complement_rank hQ
  have he := hp.semiconj_blockTriangular hQ
  rw [End.minorsIdeal_range_sub_scalar_congr _ he a,
    End.minorsIdeal_range_sub_scalar_congr _ he b]
  refine End.minorsIdeal_range_blockTriangular_sub_eq _ _ _ (fun p ↦ ?_) (fun p ↦ ?_)
  · rw [P.rankAtStalk_toSubmodule hd]
    exact (le_min_iff.mp hk).1
  · exact (le_min_iff.mp hk).2.trans (hq _).ge

/-- For any chosen complement, exchange is possible where the gap and
the maximal relevant minors of the off-diagonal block generate the unit ideal. -/
theorem canExchange_iff_block {Q : Submodule R M} (hQ : IsCompl P.toSubmodule Q) :
    CanExchange T a b r s ↔
      (range (hp.block Q)).minorsIdeal (min r s) ⊔ Ideal.span {b - a} = ⊤ := by
  constructor
  · intro h
    rw [hp.minorsIdeal_block_sup hQ]
    exact h.minorsIdeal_sup_eq_top hd
  · intro h
    obtain ⟨hfin, hproj, hq⟩ := complement_rank hQ
    exact ((canExchange_blockTriangular_iff a b (hp.block Q)
      (P.rankAtStalk_toSubmodule hd) hq).mpr h).congr _ (hp.semiconj_blockTriangular hQ)

/-- Exchange by subbundles is possible exactly on the unit locus
of the maximal relevant minors of the first shifted image. -/
theorem canExchange_iff_minorsIdeal_eq_top :
    CanExchange T a b r s ↔ (range (T - a • 1)).minorsIdeal (min r s) = ⊤ := by
  obtain ⟨Q, hQ⟩ := P.toSubmodule.isComplemented_of_projective_quotient
  obtain ⟨hfin, hproj, hq⟩ := complement_rank hQ
  rw [hp.canExchange_iff_block hd hQ,
    End.minorsIdeal_range_sub_scalar_congr _ (hp.semiconj_blockTriangular hQ),
    End.range_blockTriangular_sub_left, minorsIdeal_range_prod_smul_id_eq_top_iff _ _
      (fun p ↦ (min_le_right r s).trans (hq p).ge)]

end Grassmannian.HasScalarSteps

end Module
