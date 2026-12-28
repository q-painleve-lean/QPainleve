/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Criterion
public import TauCeti.LinearAlgebra.Exact

/-! # Exchange at a repeated eigenvalue on a short exact sequence -/

public section

open LinearMap Module Function
open scoped Module.Grassmannian

variable {R V M W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
    {i : V →ₗ[R] M} {p : M →ₗ[R] W} (h : Exact i p) (hi : Injective i) (hp : Surjective p)

open Module.Grassmannian

variable {T : End R M} {a : R} {C : W →ₗ[R] V}
    (ht : T - a • 1 = i ∘ₗ C ∘ₗ p)
    {r s : ℕ} [Module.Finite R W] [Projective R W]
    (hs : ∀ x, rankAtStalk (R := R) W x = s)

include ht in
/-- The factorization of the shifted operator through the outer terms
realizes the middle step as a point with two equal scalar factors. -/
theorem Module.Grassmannian.HasScalarSteps.of_comp (hzero : p ∘ₗ i = 0) :
    (ofSurjective p hp hs).HasScalarSteps T a a := by
  rw [HasScalarSteps.iff_range_ker, toSubmodule_ofSurjective, ht]
  exact ⟨(range_comp_le_range _ _).trans (range_le_ker_iff.mpr hzero),
    ker_le_ker_comp p (i ∘ₗ C)⟩

namespace Function.Exact

variable [Module.Finite R V] [Projective R V] (hr : ∀ x, rankAtStalk (R := R) V x = r)

include h hi hp ht hs hr

/-- At a collision the map from the second factor to the first detects
exchange intrinsically. Its maximal minors suffice over any base ring. -/
theorem canExchange_iff_minorsIdeal :
    CanExchange T a a r s ↔ (range C).minorsIdeal (min r s) = ⊤ := by
  obtain ⟨e, he, -⟩ := h.exists_linearEquiv_prod_of_projective hi hp
  have hg : LeftInverse (fst R V W ∘ₗ e.toLinearMap) i := by
    intro x
    simp [he]
  have := Module.Finite.equiv e.symm
  have := Projective.of_equiv e.symm
  have hd (x) : rankAtStalk (R := R) M x = s + r := by
    rw [rankAtStalk_eq_of_equiv e, rankAtStalk_prod, Pi.add_apply, hr, hs, add_comm]
  have hP := HasScalarSteps.of_comp hp ht hs h.linearMap_comp_eq_zero
  rw [hP.canExchange_iff_minorsIdeal_eq_top hd, ht, LinearMap.minorsIdeal_range_comp_eq hg hp]

/-- When the first factor is smaller, the exchange condition asks
for surjectivity onto that factor. -/
theorem canExchange_iff_surjective (hrs : r ≤ s) :
    CanExchange T a a r s ↔ Surjective C := by
  rw [h.canExchange_iff_minorsIdeal hi hp ht hs hr, min_eq_left hrs,
    minorsIdeal_range_eq_top_iff_surjective C hr]

/-- When the second factor is smaller, its map must be split injective.
Injectivity on the original ring alone would not suffice. -/
theorem canExchange_iff_exists_leftInverse (hsr : s ≤ r) :
    CanExchange T a a r s ↔ ∃ g : V →ₗ[R] W, g ∘ₗ C = LinearMap.id := by
  rw [h.canExchange_iff_minorsIdeal hi hp ht hs hr, min_eq_right hsr,
    minorsIdeal_range_eq_top_iff_exists_leftInverse C hs]

/-- At equal ranks the exchange criterion is exactly invertibility of
the map joining the two occurrences of the scalar. -/
theorem canExchange_iff_bijective (he : r = s) :
    CanExchange T a a r s ↔ Bijective C := by
  have he' := h.canExchange_iff_surjective hi hp ht hs hr he.le
  refine ⟨fun hx ↦ ⟨?_, he'.mp hx⟩, fun hc ↦ he'.mpr hc.2⟩
  obtain ⟨g, hg⟩ := (h.canExchange_iff_exists_leftInverse hi hp ht hs hr he.ge).mp hx
  exact LinearMap.injective_of_comp_eq_id C g hg

end Function.Exact
