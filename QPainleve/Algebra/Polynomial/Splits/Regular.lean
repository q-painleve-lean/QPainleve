/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits

/-! # Regularity of a split polynomial action -/

public section

open Polynomial

variable {K A M : Type*}

/-- Regularity of a split polynomial with unit leading coefficient can be checked on its roots
under any multiplicative map into an acting monoid. -/
theorem Polynomial.Splits.isSMulRegular_iff [CommRing K] [IsDomain K] [Monoid A]
    [MulAction A M] {p : K[X]} (hp : p.Splits) (hu : IsUnit p.leadingCoeff)
    (f : K[X] →* A) :
    IsSMulRegular M (f p) ↔ ∀ c ∈ p.roots, IsSMulRegular M (f (X - C c)) := by
  have hn := leadingCoeff_ne_zero.mp hu.ne_zero
  constructor
  · intro h c hc
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr ((mem_roots hn).mp hc)
    rw [hq, mul_comm, map_mul] at h
    exact h.of_mul
  · intro h
    rw [hp.eq_prod_roots, map_mul]
    refine (((isUnit_C.mpr hu).map f).isSMulRegular M).mul ?_
    refine Multiset.prod_induction (fun q ↦ IsSMulRegular M (f q)) _ ?_ (by simp) ?_
    · intro u v hu' hv'
      rw [map_mul]
      exact hu'.mul hv'
    · exact Multiset.forall_mem_map_iff.mpr h
