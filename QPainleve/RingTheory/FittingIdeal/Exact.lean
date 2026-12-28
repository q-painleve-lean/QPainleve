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

/-- A split injection on the left and a surjection on the right preserve
all determinantal ideals of a linear map, even between unrelated modules. -/
theorem LinearMap.minorsIdeal_range_comp_eq {R V M N W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid W] [Module R W] {i : V →ₗ[R] M} {g : M →ₗ[R] V} {p : N →ₗ[R] W}
    (hg : LeftInverse g i) (hp : Surjective p) (C : W →ₗ[R] V) (k : ℕ) :
    (range (i ∘ₗ C ∘ₗ p)).minorsIdeal k = (range C).minorsIdeal k := by
  rw [range_comp, range_comp_of_range_eq_top C (range_eq_top.mpr hp),
    Submodule.minorsIdeal_map_of_leftInverse hg]

namespace Function.Exact

variable {R V M W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
    {i : V →ₗ[R] M} {p : M →ₗ[R] W} (h : Exact i p) (hi : Injective i) (hp : Surjective p)

include h hi hp in
/-- For a short exact sequence with projective quotient, any map from
the quotient to the submodule has the same determinantal ideals as
the resulting endomorphism of the middle module, in every size. -/
theorem minorsIdeal_range_comp_eq [Projective R W] (C : W →ₗ[R] V) (k : ℕ) :
    (range (i ∘ₗ C ∘ₗ p)).minorsIdeal k = (range C).minorsIdeal k := by
  obtain ⟨g, hg⟩ :=
    LinearMap.lcomp_surjective_of_exact_of_projective (T := R) V hi h hp LinearMap.id
  exact LinearMap.minorsIdeal_range_comp_eq (g := g) (LinearMap.congr_fun hg) hp C k

end Function.Exact
