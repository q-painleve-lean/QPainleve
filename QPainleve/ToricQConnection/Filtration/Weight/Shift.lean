/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Weight.Basic
public import QPainleve.ToricQConnection.Filtration.Shift

/-!
# Translation of the boundary evaluations
-/

public section

open Submodule

namespace QPainleve.ToricQConnection

universe w

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι Λ : Type*} [Fintype ι] {L : Λ → Type*}
    [∀ l, AddCommMonoid (L l)] [∀ l, Module R (L l)]
    {a : ∀ l, L l →ₗ[R] Module.End R M} {wgt : Λ → ι → ℤ}
    {β : ι → Λ} {p : ∀ i, L (β i) →ₗ[R] R}
    {d : ι → ℤ} {q : Rˣ} {P : ι → ℤ → Submodule R M}

/-- Translating the evaluation functional by q^h changes the grading by h. -/
theorem HasWeightFiltration.shift (hp : HasWeightFiltration.{w} a wgt β p d q P)
    {h : ι → ℤ} (hh : h ⬝ᵥ d = 0) :
    HasWeightFiltration.{w} a wgt β (fun i ↦ (↑(q ^ h i) : R) • p i) d q (shiftSteps h P) where
  toUniversalSteps := hp.toUniversalSteps.shift hh
  homogeneous l i n := by
    rw [shiftSteps_apply, hp.homogeneous, shiftSteps_apply, add_right_comm]
  scalar i n x hx b := by
    rw [shiftSteps_apply] at hx
    rw [shiftSteps_apply, add_right_comm n 1, LinearMap.smul_apply, smul_eq_mul,
      mul_comm _ (p i b), mul_assoc, ← Units.val_mul, ← zpow_add, add_comm (h i)]
    exact hp.scalar i _ x hx b

end QPainleve.ToricQConnection
