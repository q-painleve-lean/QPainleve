/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Intertwiner.Restriction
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
  have hP' : ∀ i, toLinearEquiv p.F • P i = P (i + 1) := hP
  have hQ' : ∀ i, toLinearEquiv p.F • Q i = Q (i + 1) := hQ
  have ht : ⨆ i : ℤ, p.F ^ i • (P 0 ⊓ Q 0) = ⊤ := by
    have e (i : ℤ) : p.F ^ i • (P 0 ⊓ Q 0) = P i ⊓ Q i := by
      change generalLinearEquiv R M (p.F ^ i) • (P 0 ⊓ Q 0) = _
      rw [map_zpow]
      exact zpow_smul_inf_of_shift hP' hQ' i
    simp_rw [e]
    exact hp.iSup_inf_eq_top hq hs he he'
  rw [p.existsUnique_semiconj_lift_iff_of_iSup_zpow_smul_eq_top r le_rfl
    (map_le_iff_le_comap.mpr (fun x hx ↦ hX x hx)) ht]
  refine and_congr ?_ (existsUnique_semiconj_of_opposite_iff hp hq hs he he'
    hP' hQ' (toLinearEquiv r.F) f)
  refine ⟨fun h x ↦ h x _ rfl, fun h x y e ↦ ?_⟩
  rw [← show (⟨p.X • x.val, hX _ x.prop⟩ : ↥(P 0 ⊓ Q 0)) = y from Subtype.ext e]
  exact h x

end QPainleve.IntegralTorus.Operators
