/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.OperatorAction
import QPainleve.Algebra.QuantumTorus.Intertwiner
import QPainleve.Algebra.Module.Filtration.Opposite
import QPainleve.Order.OppositeChains
import Mathlib.Order.SuccPred.Int
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.LinearAlgebra.Submodule.EqOn

/-! # Extending maps on a single intersection to quantum torus intertwiners -/

public section

open scoped Pointwise
open Module Submodule

namespace QPainleve.IntegralTorus.Operators

section

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {q : Rˣ}
    (p : Operators q (End R M)) (r : Operators q (End R N))

/-- For maps commuting with the shift it suffices to check coordinate compatibility
on a submodule whose translates span. -/
theorem semiconj_lift_iff_of_iSup_zpow_smul_eq_top {H : Submodule R M}
    (ht : ⨆ i : ℤ, p.F ^ i • H = ⊤) (g : M →ₗ[R] N)
    (hf : ∀ x, g (p.F • x) = r.F • g x) :
    (∀ z, Function.Semiconj g (p.lift z) (r.lift z)) ↔
      ∀ x ∈ H, g (p.X • x) = r.X • g x := by
  rw [semiconj_lift_iff]
  refine ⟨fun h x _ ↦ h.1 x, fun h ↦ ⟨?_, hf⟩⟩
  have he (i : ℤ) (x : M) : g (p.F ^ i • x) = r.F ^ i • g x :=
    TauCeti.apply_zpow_smul (a := p.F) (b := r.F) (f := g) hf i x
  suffices g.comp p.X.val = r.X.val.comp g from fun x ↦ DFunLike.congr_fun this x
  apply hom_ext_of_iSup_eq_top ht
  rintro i _ ⟨x, hx, rfl⟩
  change g (p.X • p.F ^ i • x) = r.X • g (p.F ^ i • x)
  rw [p.X_F_zpow, map_smul, he, h x hx, he, r.X_F_zpow]

end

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
