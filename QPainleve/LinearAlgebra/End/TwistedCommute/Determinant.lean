/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
import QPainleve.LinearAlgebra.Basis.Finrank
import QPainleve.LinearAlgebra.End.TwistedCommute.BaseChange
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The dimension obstruction for a pair of twisted commuting endomorphisms

Taking determinants forces the twisting scalar raised to the dimension
to be one. The argument applies on any common finite torsion-free invariant
submodule over a domain.
-/

public section

open Module
open scoped TensorProduct

namespace LinearMap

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

/-- An injective twisted pair over a domain gives a rank obstruction after
passing to the fraction field, even when the module has torsion. -/
theorem pow_finrank_eq_one_of_twisted_commute
    (hb : Function.Injective B) (hu : Function.Injective U)
    (h : ∀ x, B (U x) = q • U (B x)) : q ^ finrank R M = 1 := by
  let K := FractionRing R
  have hr : finrank K (K ⊗[R] M) = finrank R M := by
    rw [IsFractionRing.finrank_right_eq R]
    exact IsLocalizedModule.finrank_eq (nonZeroDivisors R) (TensorProduct.mk R K M 1) le_rfl
  have hB : Function.Injective (B.baseChange K) :=
    Module.Flat.lTensor_preserves_injective_linearMap B hb
  have hU : Function.Injective (U.baseChange K) :=
    Module.Flat.lTensor_preserves_injective_linearMap U hu
  apply IsFractionRing.injective R K
  rw [map_pow, map_one, ← hr]
  refine pow_finrank_eq_one_of_twisted_commute_of_regular
    (B := B.baseChange K) (U := U.baseChange K) ?_ (twisted_commute_baseChange K h)
  have hn : (U.baseChange K ∘ₗ B.baseChange K).det ≠ 0 := fun hz ↦
    (bot_lt_ker_of_det_eq_zero hz).ne' (ker_eq_bot.mpr (hU.comp hB))
  exact (IsRegular.of_ne_zero hn).right

/-- Two injective operators with twist of infinite order force the whole finite
torsion-free module to vanish. -/
theorem subsingleton_of_twisted_commute_of_injective
    [Module.IsTorsionFree R M] [Module.Finite R M]
    (hq : ¬ IsOfFinOrder q) (hb : Function.Injective B) (hu : Function.Injective U)
    (h : ∀ x, B (U x) = q • U (B x)) : Subsingleton M := by
  exact Module.subsingleton_of_pow_finrank_eq_one hq
    (pow_finrank_eq_one_of_twisted_commute hb hu h)

variable {P : Submodule R M} (hb : Set.InjOn B P) (hu : Set.InjOn U P)
    (h : ∀ x ∈ P, B (U x) = q • U (B x))
    (hB : P ≤ P.comap B) (hU : P ≤ P.comap U)

include hb hu h hB hU

/-- Every common invariant submodule satisfies the same
dimension obstruction, even in an infinite-dimensional ambient module. -/
theorem pow_finrank_eq_one_of_invariant : q ^ finrank R P = 1 :=
  pow_finrank_eq_one_of_twisted_commute (M := P)
    (B := B.restrict (fun _ hx ↦ hB hx)) (U := U.restrict (fun _ hx ↦ hU hx))
    ((Set.MapsTo.restrict_inj (show Set.MapsTo B P P from fun _ hx ↦ hB hx)).mpr hb)
    ((Set.MapsTo.restrict_inj (show Set.MapsTo U P P from fun _ hx ↦ hU hx)).mpr hu)
    (fun x ↦ Subtype.ext (h x x.property))

/-- At a scalar of infinite order, such a submodule must vanish. -/
theorem eq_bot_of_twisted_commute [Module.IsTorsionFree R P] [Module.Finite R P]
    (hq : ¬ IsOfFinOrder q) : P = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot]
  exact Module.subsingleton_of_pow_finrank_eq_one hq (pow_finrank_eq_one_of_invariant hb hu h hB hU)

end LinearMap
