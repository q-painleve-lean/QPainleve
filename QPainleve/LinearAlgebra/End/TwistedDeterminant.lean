/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.GroupTheory.OrderOfElement

/-!
# The dimension obstruction for a pair of twisted commuting endomorphisms

Taking determinants forces the twisting scalar raised to the dimension
to be one. The argument applies on any common finite free invariant
submodule over a domain.
-/

public section

namespace LinearMap

open Module

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    {B U : Module.End R M} {q : R}

/-- The determinant obstruction for injective endomorphisms of a finite
free module over a domain. -/
theorem pow_finrank_eq_one_of_twisted_commute [Module.Free R M] [Module.Finite R M]
    (hb : Function.Injective B) (hu : Function.Injective U)
    (h : ∀ x, B (U x) = q • U (B x)) : q ^ finrank R M = 1 := by
  have he : B ∘ₗ U = q • (U ∘ₗ B) := LinearMap.ext h
  have hn : (U ∘ₗ B).det ≠ 0 := fun hh ↦
    det_eq_zero_iff_ker_ne_bot.mp hh (ker_eq_bot.mpr (hu.comp hb))
  apply mul_right_cancel₀ hn
  rw [one_mul, ← det_smul, ← he, det_comp, det_comp, mul_comm]

/-- Every common invariant finite free submodule satisfies the same
dimension obstruction, even in an infinite-dimensional ambient module. -/
theorem pow_finrank_eq_one_of_invariant (hb : Function.Injective B) (hu : Function.Injective U)
    (h : ∀ x, B (U x) = q • U (B x)) {P : Submodule R M}
    [Module.Free R P] [Module.Finite R P] (hB : P ≤ P.comap B) (hU : P ≤ P.comap U) :
    q ^ finrank R P = 1 := by
  refine pow_finrank_eq_one_of_twisted_commute (M := P)
    (B := B.restrict (fun _ hx ↦ hB hx))
    (U := U.restrict (fun _ hx ↦ hU hx)) ?_ ?_ (fun x ↦ Subtype.ext (h x))
  · rw [injective_restrict_iff, ker_eq_bot.mpr hb]
    exact disjoint_bot_right
  · rw [injective_restrict_iff, ker_eq_bot.mpr hu]
    exact disjoint_bot_right

/-- At a scalar of infinite order, such a submodule must vanish. -/
theorem eq_bot_of_twisted_commute (hq : ¬ IsOfFinOrder q)
    (hb : Function.Injective B) (hu : Function.Injective U)
    (h : ∀ x, B (U x) = q • U (B x)) {P : Submodule R M}
    [Module.Free R P] [Module.Finite R P] (hB : P ≤ P.comap B) (hU : P ≤ P.comap U) :
    P = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot, ← finrank_eq_zero_iff_of_free R]
  exact Nat.eq_zero_of_not_pos fun hp ↦ hq (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, hp, pow_finrank_eq_one_of_invariant hb hu h hB hU⟩)

end LinearMap
