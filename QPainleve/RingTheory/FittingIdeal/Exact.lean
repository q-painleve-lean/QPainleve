/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Exact
public import TauCeti.RingTheory.FittingIdeal.Basic

/-! # Determinantal ideals of maps through a short exact sequence -/

public section

open LinearMap Module Function

namespace Function.Exact

variable {R V M W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
    {i : V →ₗ[R] M} {p : M →ₗ[R] W} (h : Exact i p) (hi : Injective i) (hp : Surjective p)

include h hi hp

/-- For a short exact sequence with projective quotient, any map from
the quotient to the submodule has the same determinantal ideals as
the resulting endomorphism of the middle module, in every size. -/
theorem minorsIdeal_range_comp_eq [Projective R W] (C : W →ₗ[R] V) (k : ℕ) :
    (range (i ∘ₗ C ∘ₗ p)).minorsIdeal k = (range C).minorsIdeal k := by
  obtain ⟨e, he, -⟩ := h.exists_linearEquiv_prod_of_projective hi hp
  have hl : LeftInverse (fst R V W ∘ₗ e.toLinearMap) i := by
    intro x
    simp [he]
  rw [range_comp, range_comp, range_eq_top.mpr hp, Submodule.map_top,
    Submodule.minorsIdeal_map_of_leftInverse hl]

end Function.Exact
