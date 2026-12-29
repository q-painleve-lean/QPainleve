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

/-- Scalar action on an invariant submodule modulo any error submodule respects powers. -/
theorem pow_sub_smul_mem_of_scalar {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] {Q P : Submodule R M} (T : Module.End R M) (hP : P ≤ P.comap T)
    {a : R} (ha : ∀ x ∈ P, T x - a • x ∈ Q) (k : ℕ) {x : M} (hx : x ∈ P) :
    (T ^ k) x - a ^ k • x ∈ Q := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, pow_succ, mul_smul]
    have ht : T x ∈ P := hP hx
    simpa only [smul_sub, sub_add_sub_cancel] using
      Q.add_mem (ih ht) (Q.smul_mem (a ^ k) (ha x hx))

/-- Shifting an operator by a scalar shifts its action on a filtration step
by the same scalar. -/
theorem sub_smul_mem_of_scalar {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {Q P : Submodule R M} (T : Module.End R M) {a : R}
    (ha : ∀ x ∈ P, T x - a • x ∈ Q) (μ : R) (x : M) (hx : x ∈ P) :
    (T - μ • (1 : Module.End R M)) x - (a - μ) • x ∈ Q := by
  change T x - μ • x - (a - μ) • x ∈ Q
  rw [sub_smul, sub_sub_sub_cancel_right]
  exact ha x hx

end Module.End

/-- The first scalar step of a nonempty monotone filtration makes the
bottom submodule invariant under the endomorphism. -/
theorem Submodule.first_le_comap_of_scalar {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] {T : Module.End R M} {n : ℕ} {c : Fin n → R} (Q : Submodule R M)
    {F : Fin (n + 1) → Submodule R M} (h₀ : F 0 = Q) (hm : Monotone F)
    (hs : ∀ (i : Fin n) (x : M), x ∈ F i.succ → T x - c i • x ∈ F i.castSucc)
    (hn : 0 < n) : Q ≤ Q.comap T := by
  rw [← h₀]
  let i : Fin n := ⟨0, hn⟩
  exact T.le_comap_of_scalar le_rfl (c i) fun x hx ↦
    hs i x (hm (Fin.castSucc_le_succ i) hx)
