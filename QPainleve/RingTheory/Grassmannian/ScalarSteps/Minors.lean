/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Exchange
public import QPainleve.RingTheory.FittingIdeal.Shift
public import QPainleve.RingTheory.Grassmannian.Minors

/-! # Intrinsic minors on the exchange locus -/

public section

open LinearMap Submodule
open scoped Module.Grassmannian

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

namespace Grassmannian

variable {r s : ℕ} [Module.Finite R M] [Module.Projective R M]
    (hd : ∀ p, rankAtStalk (R := R) M p = s + r)

include hd

/-- Any of the subbundle tests for exchange forces the shifted image
to have at least min(r,s) independent columns at a collision. -/
theorem CanExchange.minorsIdeal_sup_eq_top {T : End R M} {a b : R}
    (h : CanExchange T a b r s) :
    (range (T - a • 1)).minorsIdeal (min r s) ⊔ Ideal.span {b - a} = ⊤ := by
  rcases iff_isUnit_or_range.mp h with hu | ⟨P, hp⟩ | ⟨Q, hq⟩
  · rw [Ideal.span_singleton_eq_top.mpr (IsUnit.sub_iff.mp hu), sup_top_eq]
  · rw [End.minorsIdeal_range_sub_scalar_sup, hp]
    exact top_unique ((P.minorsIdeal_toSubmodule hd).ge.trans
      ((minorsIdeal_antitone _ (min_le_left r s)).trans le_sup_left))
  · rw [hq]
    have hd' : ∀ p, rankAtStalk (R := R) M p = r + s := by simpa [add_comm] using hd
    exact top_unique ((Q.minorsIdeal_toSubmodule hd').ge.trans
      ((minorsIdeal_antitone _ (min_le_right r s)).trans le_sup_left))

end Grassmannian

end Module
