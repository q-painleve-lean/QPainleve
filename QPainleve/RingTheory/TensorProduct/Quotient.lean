/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.RingTheory.TensorProduct.BaseChange.Kernel
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact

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
  refine ⟨fun hg ↦ hf.ker_eq_span_image_ker_of_surjective hg hp q (fun x ↦ (h x).symm), ?_⟩
  intro hk
  refine IsBaseChange.of_right_exact S (TensorProduct.mk R S (ker p) 1) f g
    (f' := (f.comp (ker p).subtype).liftBaseChange S) (g' := q) ?_ (LinearMap.ext h)
    (TensorProduct.isBaseChange R (ker p) S) hf (exact_subtype_ker_map p) hp ?_ hq
  · ext x
    simp
  · rw [LinearMap.exact_iff, range_liftBaseChange, LinearMap.range_comp,
      Submodule.range_subtype, Submodule.map_coe, hk]

end IsBaseChange
