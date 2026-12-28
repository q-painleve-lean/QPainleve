/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.End.TwistedDeterminant
public import QPainleve.RingTheory.LocalProperties.Fiber.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Finite modules with twisted commuting operators over a base ring

The residue field obstruction is detected by the support of a finite
module. In particular no flatness or reducedness is needed.
-/

public section

namespace LinearMap

open Module TensorProduct

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {B U : Module.End R M} {q : R}

/-- Twisted commutation persists on the whole extended module. -/
theorem twisted_commute_baseChange (S : Type*) [Ring S] [Algebra R S]
    (h : ∀ x, B (U x) = q • U (B x)) (x : S ⊗[R] M) :
    B.baseChange S (U.baseChange S x) = algebraMap R S q • U.baseChange S (B.baseChange S x) := by
  rw [algebraMap_smul, ← comp_apply, ← comp_apply, ← baseChange_comp, ← baseChange_comp,
    show B ∘ₗ U = q • (U ∘ₗ B) from LinearMap.ext h, baseChange_smul, LinearMap.smul_apply]

variable [Module.Finite R M]

/-- At each prime the twist raised to the fibre dimension is one.
Surjectivity of the operators suffices. -/
theorem pow_finrank_fiber_eq_one_of_twisted_commute
    (hb : Function.Surjective B) (hu : Function.Surjective U)
    (h : ∀ x, B (U x) = q • U (B x)) (p : PrimeSpectrum R) :
    algebraMap R p.asIdeal.ResidueField q ^
      finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M) = 1 :=
  pow_finrank_eq_one_of_twisted_commute
    (LinearMap.injective_iff_surjective.mpr (baseChange_surjective _ hb))
    (LinearMap.injective_iff_surjective.mpr (baseChange_surjective _ hu))
    (twisted_commute_baseChange _ h)

/-- A finite module with two surjective operators vanishes when their
twist has infinite order at every maximal ideal. -/
theorem subsingleton_of_twisted_commute
    (hq : ∀ (m : Ideal R) [m.IsMaximal], ¬ IsOfFinOrder (algebraMap R m.ResidueField q))
    (hb : Function.Surjective B) (hu : Function.Surjective U)
    (h : ∀ x, B (U x) = q • U (B x)) : Subsingleton M := by
  rw [← Submodule.subsingleton_iff (R := R), ← subsingleton_iff_bot_eq_top]
  suffices Function.Surjective (0 : Module.End R M) by
    rwa [← range_eq_top, range_zero] at this
  refine surjective_of_lTensor_residueField_maximal _ fun m hm ↦ ?_
  have h0 : Subsingleton (m.ResidueField ⊗[R] M) := by
    rw [← finrank_eq_zero_iff_of_free m.ResidueField]
    exact Nat.eq_zero_of_not_pos fun hp ↦ hq m (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨_, hp, pow_finrank_fiber_eq_one_of_twisted_commute hb hu h ⟨m, hm.isPrime⟩⟩)
  exact Function.surjective_to_subsingleton _

end LinearMap

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {B U : Module.End R M} {q : R}

/-- A finite invariant submodule vanishes under two surjective restrictions
when the twisting scalar has infinite order at every maximal ideal. -/
theorem eq_bot_of_twisted_surjections {P : Submodule R M} [Module.Finite R P]
    (hq : ∀ (m : Ideal R) [m.IsMaximal], ¬ IsOfFinOrder (algebraMap R m.ResidueField q))
    (hb : P.map B = P) (hu : P.map U = P) (h : ∀ x, B (U x) = q • U (B x)) :
    P = ⊥ := by
  have hs {T : Module.End R M} (ht : P.map T = P) :
      Function.Surjective (T.restrict (p := P) (q := P)
        (fun _ hx ↦ map_le_iff_le_comap.mp ht.le hx)) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_restrict, comap_subtype_eq_top]
    exact ht.ge
  rw [← subsingleton_iff_eq_bot]
  exact LinearMap.subsingleton_of_twisted_commute hq (hs hb) (hs hu) (fun x ↦ Subtype.ext (h x))

end Submodule
