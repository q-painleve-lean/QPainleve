/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-! # Scalar extension of quotient presentations -/

public section

open Function LinearMap Submodule

namespace IsBaseChange

variable {R S M N V W : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Module S W] [IsScalarTower R S W]
    {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    {g : V →ₗ[R] W} {p : M →ₗ[R] V} {q : N →ₗ[S] W}

include hf in
/-- In a commuting square with surjective rows and scalar extension on
the left, the right side is a scalar extension exactly when the original
relations generate the new ones. No flatness is required. -/
theorem quotient_iff_ker_eq_span_image (hp : Surjective p) (hq : Surjective q)
    (h : ∀ x, g (p x) = q (f x)) :
    IsBaseChange S g ↔ ker q = span S (f '' ker p) := by
  have hc : (g.liftBaseChange S).comp (p.baseChange S) = q.comp hf.equiv.toLinearMap := by
    rw [hf.equiv_toLinearMap]
    exact liftBaseChange_comp_baseChange S (LinearMap.ext h)
  have hs : Surjective (g.liftBaseChange S) := by
    have := hq.comp hf.equiv.surjective
    change Surjective (q.comp hf.equiv.toLinearMap) at this
    rw [← hc, LinearMap.coe_comp] at this
    exact Surjective.of_comp this
  rw [IsBaseChange.iff_liftBaseChange_bijective, Bijective, and_iff_left hs,
    ← ker_eq_bot, ← (comap_injective_of_surjective (p.baseChange_surjective S hp)).eq_iff,
    ← ker_comp, hc, comap_bot, ker_comp, ker_baseChange_of_surjective S p hp,
    hf.span_image_eq_map_baseChange,
    ← (comap_injective_of_surjective (f := hf.equiv.toLinearMap) hf.equiv.surjective).eq_iff,
    comap_map_eq_of_injective hf.equiv.injective]

end IsBaseChange
