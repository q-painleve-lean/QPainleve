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

include hp

/-- The gap and the minors of the block together give an intrinsic ideal,
independent of the choice of complement. -/
theorem minorsIdeal_block_sup
    {Q : Submodule R M} (hQ : IsCompl P.toSubmodule Q) (k : ℕ) :
    (range (hp.block Q)).minorsIdeal k ⊔ Ideal.span {b - a} =
      (range (T - a • 1)).minorsIdeal k ⊔ Ideal.span {b - a} := by
  rw [End.minorsIdeal_range_sub_scalar_congr _ (hp.semiconj_blockTriangular hQ),
    End.minorsIdeal_range_blockTriangular_sub_left_sup]

variable [Module.Finite R M] [Projective R M]
    (hd : ∀ p, rankAtStalk (R := R) M p = s + r)

include hd

/-- The two shifted images have identical determinantal ideals in all
sizes up to the smaller scalar factor, even on a nonreduced base. -/
theorem minorsIdeal_sub_eq {k : ℕ} (hk : k ≤ min r s) :
    (range (T - a • 1)).minorsIdeal k = (range (T - b • 1)).minorsIdeal k := by
  obtain ⟨Q, hQ⟩ := P.toSubmodule.isComplemented_of_projective_quotient
  have := Module.Finite.equiv (quotientEquivOfIsCompl _ _ hQ)
  have := Module.Projective.of_equiv (quotientEquivOfIsCompl _ _ hQ)
  have he := hp.semiconj_blockTriangular hQ
  rw [End.minorsIdeal_range_sub_scalar_congr _ he a,
    End.minorsIdeal_range_sub_scalar_congr _ he b]
  refine End.minorsIdeal_range_blockTriangular_sub_eq _ _ _ (fun p ↦ ?_) (fun p ↦ ?_)
  · rw [P.rankAtStalk_toSubmodule hd]
    exact (le_min_iff.mp hk).1
  · rw [← rankAtStalk_eq_of_equiv (quotientEquivOfIsCompl _ _ hQ), P.rankAtStalk_eq]
    exact (le_min_iff.mp hk).2

/-- Exchange by subbundles is possible exactly on the unit locus
of the maximal relevant minors of the first shifted image. -/
theorem canExchange_iff_minorsIdeal_eq_top :
    CanExchange T a b r s ↔ (range (T - a • 1)).minorsIdeal (min r s) = ⊤ := by
  obtain ⟨Q, hQ⟩ := P.toSubmodule.isComplemented_of_projective_quotient
  have := Module.Finite.equiv (quotientEquivOfIsCompl _ _ hQ)
  have := Module.Projective.of_equiv (quotientEquivOfIsCompl _ _ hQ)
  have hq : ∀ p, rankAtStalk (R := R) Q p = s := by
    intro p
    rw [← rankAtStalk_eq_of_equiv (quotientEquivOfIsCompl _ _ hQ), P.rankAtStalk_eq]
  have he := hp.semiconj_blockTriangular hQ
  rw [End.minorsIdeal_range_sub_scalar_congr _ he, End.range_blockTriangular_sub_left,
    minorsIdeal_range_prod_smul_id_eq_top_iff _ _
      (fun p ↦ (min_le_right r s).trans (hq p).ge)]
  constructor
  · intro h
    rw [hp.minorsIdeal_block_sup hQ]
    exact h.minorsIdeal_sup_eq_top hd
  · intro h
    exact ((canExchange_blockTriangular_iff a b (hp.block Q)
      (P.rankAtStalk_toSubmodule hd) hq).mpr h).congr _ he

end Grassmannian.HasScalarSteps

end Module
