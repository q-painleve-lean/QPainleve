/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant

/-!
# The dimension obstruction for a pair of twisted commuting endomorphisms

Taking determinants forces the twisting scalar raised to the dimension
to be one. The argument applies on any common finite free invariant
submodule over a domain.
-/

public section

namespace LinearMap

open Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {B U : Module.End R M} {q : R}

/-- The determinant obstruction needs only right cancellation by the reverse determinant. -/
theorem pow_finrank_eq_one_of_twisted_commute_of_regular [Module.Free R M]
    (hd : IsRightRegular (U ∘ₗ B).det)
    (h : ∀ x, B (U x) = q • U (B x)) : q ^ finrank R M = 1 := by
  have he : B ∘ₗ U = q • (U ∘ₗ B) := LinearMap.ext h
  apply hd
  change q ^ finrank R M * (U ∘ₗ B).det = 1 * (U ∘ₗ B).det
  rw [one_mul, ← det_smul, ← he, det_comp, det_comp, mul_comm]

variable [IsDomain R]

/-- The determinant obstruction for injective endomorphisms of a finite
free module over a domain. -/
theorem pow_finrank_eq_one_of_twisted_commute [Module.Free R M] [Module.Finite R M]
    (hb : Function.Injective B) (hu : Function.Injective U)
    (h : ∀ x, B (U x) = q • U (B x)) : q ^ finrank R M = 1 := by
  have hn : (U ∘ₗ B).det ≠ 0 := fun hh ↦
    det_eq_zero_iff_ker_ne_bot.mp hh (ker_eq_bot.mpr (hu.comp hb))
  exact pow_finrank_eq_one_of_twisted_commute_of_regular (IsRegular.of_ne_zero hn).right h

/-- Two injective operators with twist of infinite order force the whole finite
free module to vanish. -/
theorem subsingleton_of_twisted_commute_of_free [Module.Free R M] [Module.Finite R M]
    (hq : ¬ IsOfFinOrder q) (hb : Function.Injective B) (hu : Function.Injective U)
    (h : ∀ x, B (U x) = q • U (B x)) : Subsingleton M := by
  rw [← finrank_eq_zero_iff_of_free R]
  exact Nat.eq_zero_of_not_pos fun hp ↦ hq (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, hp, pow_finrank_eq_one_of_twisted_commute hb hu h⟩)

variable {P : Submodule R M} (hb : Set.InjOn B P) (hu : Set.InjOn U P)
    (h : ∀ x, B (U x) = q • U (B x)) [Module.Free R P] [Module.Finite R P]
    (hB : P ≤ P.comap B) (hU : P ≤ P.comap U)

include hb hu h hB hU

/-- Every common invariant finite free submodule satisfies the same
dimension obstruction, even in an infinite-dimensional ambient module. -/
theorem pow_finrank_eq_one_of_invariant : q ^ finrank R P = 1 :=
  pow_finrank_eq_one_of_twisted_commute (M := P)
    (B := B.restrict (fun _ hx ↦ hB hx)) (U := U.restrict (fun _ hx ↦ hU hx))
    (fun x y he ↦ Subtype.ext (hb x.property y.property (congrArg Subtype.val he)))
    (fun x y he ↦ Subtype.ext (hu x.property y.property (congrArg Subtype.val he)))
    (fun x ↦ Subtype.ext (h x))

/-- At a scalar of infinite order, such a submodule must vanish. -/
theorem eq_bot_of_twisted_commute (hq : ¬ IsOfFinOrder q) : P = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot]
  exact subsingleton_of_twisted_commute_of_free (M := P)
    (B := B.restrict (fun _ hx ↦ hB hx)) (U := U.restrict (fun _ hx ↦ hU hx)) hq
    (fun x y he ↦ Subtype.ext (hb x.property y.property (congrArg Subtype.val he)))
    (fun x y he ↦ Subtype.ext (hu x.property y.property (congrArg Subtype.val he)))
    (fun x ↦ Subtype.ext (h x))

end LinearMap
