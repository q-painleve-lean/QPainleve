/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.FittingIdeal.Content
import TauCeti.RingTheory.FittingIdeal.BaseChange

/-! # The ideal cutting out vanishing of a linear map after base change -/

public section

namespace LinearMap

/-- The order-one minors of the image cut out the base changes on which
the map vanishes. No finiteness of the source is required. -/
theorem minorsIdeal_one_range_le_ker_iff {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Projective R N]
    (f : M →ₗ[R] N) (S : Type*) [CommRing S] [Algebra R S] :
    f.range.minorsIdeal 1 ≤ RingHom.ker (algebraMap R S) ↔ f.baseChange S = 0 := by
  rw [← Ideal.map_eq_bot_iff_le_ker, ← Submodule.minorsIdeal_baseChange,
    ← LinearMap.range_baseChange, Submodule.minorsIdeal_one_eq_bot_iff
      (Module.eval_apply_injective S), LinearMap.range_eq_bot]

end LinearMap
