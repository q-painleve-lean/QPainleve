/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.End.TwistedCommute.Determinant
public import QPainleve.LinearAlgebra.End.TwistedCommute.BaseChange
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.LocalProperties.Fiber
public import TauCeti.RingTheory.Ideal.Operations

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
  let (m : {m : Ideal R // m.IsMaximal}) : m.val.IsMaximal := m.property
  refine (Module.subsingleton_iff_forall_subsingleton_tensorProduct
    (P := fun m : {m : Ideal R // m.IsMaximal} ↦ m.val.ResidueField) (R := R) ?_).mpr ?_
  · intro m hm
    exact ⟨⟨m, hm⟩, Ideal.smul_top_ne_top_of_le_ker_algebraMap m.ker_algebraMap_residueField.ge⟩
  · rintro ⟨m, hm⟩
    exact subsingleton_of_twisted_commute_of_free (hq m)
      (LinearMap.injective_iff_surjective.mpr (baseChange_surjective _ hb))
      (LinearMap.injective_iff_surjective.mpr (baseChange_surjective _ hu))
      (twisted_commute_baseChange _ h)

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
