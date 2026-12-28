/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Filtration

/-! # Powers and shifts of scalar actions on filtration steps -/

public section

namespace Module.End

/-- Scalar action modulo a lower step is compatible with powers. -/
theorem pow_sub_smul_mem_of_scalar {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] {Q P : Submodule R M} (T : Module.End R M) (h : Q ≤ P)
    {a : R} (ha : ∀ x ∈ P, T x - a • x ∈ Q) (k : ℕ) {x : M} (hx : x ∈ P) :
    (T ^ k) x - a ^ k • x ∈ Q := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, pow_succ, mul_smul]
    have ht : T x ∈ P := T.le_comap_of_scalar h a ha hx
    simpa only [smul_sub, sub_add_sub_cancel] using
      Q.add_mem (ih ht) (Q.smul_mem (a ^ k) (ha x hx))

/-- Shifting an operator by a scalar shifts its action on a filtration step
by the same scalar. -/
theorem sub_smul_mem_of_scalar {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {Q P : Submodule R M} {T : Module.End R M} {a : R}
    (ha : ∀ x ∈ P, T x - a • x ∈ Q) (μ : R) (x : M) (hx : x ∈ P) :
    (T - μ • (1 : Module.End R M)) x - (a - μ) • x ∈ Q := by
  change T x - μ • x - (a - μ) • x ∈ Q
  rw [sub_smul, sub_sub_sub_cancel_right]
  exact ha x hx

end Module.End
