/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Intertwiner
import QPainleve.Algebra.Module.Filtration.Opposite
import QPainleve.Order.OppositeChains
import Mathlib.Order.SuccPred.Int

/-! # Extending maps on a single intersection to quantum torus intertwiners -/

public section

open scoped Pointwise
open Module Submodule

namespace QPainleve.IntegralTorus.Operators

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {q : Rˣ}
    (p : Operators q (End R M)) (r : Operators q (End R N))

open LinearMap.GeneralLinearGroup in
/-- A map on the zeroth intersection extends uniquely to a quantum torus
intertwiner exactly when it respects the coordinate there and agrees with
its shift on the first overlap. -/
theorem existsUnique_semiconj_lift_of_opposite_iff {P Q : ℤ → Submodule R M}
    (hp : Antitone P) (hq : Monotone Q)
    (hs : ∀ i, P (i + 1) ⊔ Q i = ⊤)
    (he : ⨆ i, P i = ⊤) (he' : ⨆ i, Q i = ⊤)
    (hP : ∀ i, p.F • P i = P (i + 1)) (hQ : ∀ i, p.F • Q i = Q (i + 1))
    (hX : ∀ x ∈ P 0 ⊓ Q 0, p.X • x ∈ P 0 ⊓ Q 0)
    (f : ↥(P 0 ⊓ Q 0) →ₗ[R] N) :
    (∃! g : M →ₗ[R] N, (∀ x : ↥(P 0 ⊓ Q 0), g x.val = f x) ∧
      ∀ z, Function.Semiconj g (p.lift z) (r.lift z)) ↔
    (∀ x : ↥(P 0 ⊓ Q 0), f ⟨p.X • x.val, hX _ x.prop⟩ = r.X • f x) ∧
      ∀ x y : ↥(P 0 ⊓ Q 0), p.F • x.val = y.val → f y = r.F • f x := by
  constructor
  · rintro ⟨g, ⟨hg, h⟩, -⟩
    obtain ⟨hx, hf⟩ := (p.semiconj_lift_iff r g).mp h
    constructor
    · intro x
      rw [← hg, ← hg]
      exact hx _
    · intro x y e
      rw [← hg, ← hg, ← e, hf]
  rintro ⟨hx, hf⟩
  have hP' : ∀ i, toLinearEquiv p.F • P i = P (i + 1) := hP
  have hQ' : ∀ i, toLinearEquiv p.F • Q i = Q (i + 1) := hQ
  obtain ⟨g, ⟨hg, h⟩, hu⟩ :=
    (existsUnique_semiconj_of_opposite_iff hp hq hs he he' hP' hQ' (toLinearEquiv r.F) f).mpr hf
  have ht : ⨆ i : ℤ, p.F ^ i • (P 0 ⊓ Q 0) = ⊤ := by
    have e (i : ℤ) : p.F ^ i • (P 0 ⊓ Q 0) = P i ⊓ Q i := by
      change generalLinearEquiv R M (p.F ^ i) • (P 0 ⊓ Q 0) = _
      rw [map_zpow]
      exact zpow_smul_inf_of_shift hP' hQ' i
    simp_rw [e]
    exact hp.iSup_inf_eq_top hq hs he he'
  refine ⟨g, ⟨hg, (p.semiconj_lift_iff_of_iSup_zpow_smul_eq_top r ht g h).mpr ?_⟩, ?_⟩
  · intro x h
    have e := hx ⟨x, h⟩
    rw [← hg, ← hg] at e
    exact e
  · rintro u ⟨h₀, h⟩
    exact hu u ⟨h₀, ((p.semiconj_lift_iff r u).mp h).2⟩

end QPainleve.IntegralTorus.Operators
