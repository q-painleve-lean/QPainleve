/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Order.Monoid.Basic

/-! # The open weight interval in an exact sequence of modules -/

public section

open LinearMap

/-- For an additive weight positive precisely on nontrivial outer terms,
the first weight is strictly intermediate iff the image is nonzero and proper. -/
theorem Function.Exact.mem_Ioo_iff_range {R U V W : Type*} [Ring R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {f : U →ₗ[R] V} {g : V →ₗ[R] W} (hex : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    {B : Type*} [AddCommMonoid B] [PartialOrder B] [IsOrderedCancelAddMonoid B]
    {a b c : B} (he : b = a + c) (ha : 0 < a ↔ Nontrivial U) (hc : 0 < c ↔ Nontrivial W) :
    a ∈ Set.Ioo 0 b ↔ range f ≠ ⊥ ∧ range f ≠ ⊤ := by
  rw [he, Set.mem_Ioo, lt_add_iff_pos_right, ha, hc,
    ← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial,
    (LinearEquiv.ofInjective f hf).toEquiv.subsingleton_congr,
    ← (hex.linearEquivOfSurjective hg).toEquiv.subsingleton_congr,
    Submodule.subsingleton_iff_eq_bot, Submodule.Quotient.subsingleton_iff]
