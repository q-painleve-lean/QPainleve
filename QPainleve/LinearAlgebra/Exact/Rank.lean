/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import QPainleve.LinearAlgebra.Exact.BaseChange
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.RingTheory.Flat.Extensions

/-! # Stalk ranks in finite flat short exact sequences -/

public section

open Module

namespace Function.Exact

/-- Stalk ranks add when the three terms are finite and the middle and right
terms are flat. The exact sequence need not split over the original ring. -/
theorem rankAtStalk_eq_add_of_flat {R K X Y : Type*} [CommRing R]
    [AddCommGroup K] [Module R K] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [Module.Finite R X] [Module.Finite R K] [Module.Flat R X] [Module.Flat R Y]
    {f : K →ₗ[R] X} {g : X →ₗ[R] Y} (h : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) (p : PrimeSpectrum R) :
    rankAtStalk X p = rankAtStalk K p + rankAtStalk Y p := by
  have : Module.Finite R Y := Module.Finite.of_surjective g hg
  have := h.flat_left_of_injective_of_surjective hf hg
  rw [rankAtStalk_eq, rankAtStalk_eq, rankAtStalk_eq, add_comm]
  exact (LinearMap.finrank_baseChange_add_of_exact h hg p.asIdeal.ResidueField
    (LinearMap.lTensor_injective_of_exact_of_flat g hg f hf h _)).symm

end Function.Exact
