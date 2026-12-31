/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.Flag.Interval
import QPainleve.LinearAlgebra.Quotient.Subquotient.Pointwise

/-! # Intervals between translates of increasing flags -/

public section

open scoped Pointwise

namespace Submodule

variable {R M G : Type*} [Ring R] [AddCommGroup M] [Module R M] [Monoid G]
    [DistribMulAction G M] [SMulCommClass G R M] {r : ℕ} {e : G}
    {L : Submodule R M} {C : Fin (r + 1) → Submodule R M}
    (hm : Monotone C)
    (hf : ∀ i : Fin r, Module.Finite R ((C i.succ).Subquotient (C i.castSucc)))
    (hp : ∀ i : Fin r, Module.Projective R ((C i.succ).Subquotient (C i.castSucc)))
    (h₀ : C 0 = e • L) (h₁ : C (Fin.last r) = L) (he : Set.InjOn (e • · : M → M) ↑L)

include hm hf hp h₀ h₁ he

/-- All intervals between a flag stage and a nonnegative parameter
translate of another stage are finite projective over the coefficients. -/
theorem finite_projective_subquotient_pow_smul (i j : Fin (r + 1)) (k : ℕ) :
    Module.Finite R ((C i).Subquotient (e ^ k • C j)) ∧
      Module.Projective R ((C i).Subquotient (e ^ k • C j)) := by
  have h := finite_projective_subquotient hm hf hp
  have lower (i) : e • L ≤ C i := h₀ ▸ hm (Fin.zero_le i)
  have upper (i) : C i ≤ L := h₁ ▸ hm (Fin.le_last i)
  cases k with
  | zero =>
    rw [pow_zero, one_smul]
    exact h i j
  | succ k =>
    have hstep := h (Fin.last r) 0
    rw [h₀, h₁] at hstep
    obtain ⟨_, _⟩ := hstep
    have step := (lower 0).trans (upper 0)
    have hle := pow_smul_le step k
    have := Submodule.finite_subquotient_pow_smul step k
    have := Submodule.projective_subquotient_pow_smul step he k
    have hj := h (Fin.last r) j
    rw [h₁] at hj
    obtain ⟨_, _⟩ := hj
    have hek : Set.InjOn (e ^ k • · : M → M) ↑L := by
      simpa only [smul_iterate] using
        he.iterate (fun x hx ↦ step (smul_mem_pointwise_smul x e L hx)) k
    have := finite_subquotient_map L (C j) (DistribSMul.toLinearMap R M (e ^ k))
    have := projective_subquotient_map L (Q := C j) (DistribSMul.toLinearMap R M (e ^ k))
      (by
        rw [sup_eq_left.mpr (upper j), inf_comm]
        exact (LinearMap.disjoint_ker_iff_injOn.mpr hek).eq_bot.le.trans bot_le)
    have hlow := smul_mono_right (e ^ k) (upper j)
    have := finite_subquotient_trans (R := R) hle hlow
    have := projective_subquotient_trans (R := R) hle hlow
    have := finite_subquotient_map L (e ^ k • C j) (DistribSMul.toLinearMap R M e)
    have := projective_subquotient_map L (Q := e ^ k • C j) (DistribSMul.toLinearMap R M e)
      (by
        rw [sup_eq_left.mpr (hlow.trans hle), inf_comm]
        exact (LinearMap.disjoint_ker_iff_injOn.mpr he).eq_bot.le.trans bot_le)
    have hi := h i 0
    rw [h₀] at hi
    obtain ⟨_, _⟩ := hi
    have hu := lower i
    have hd := smul_mono_right e (hlow.trans hle)
    rw [pow_succ', mul_smul]
    exact ⟨finite_subquotient_trans hu hd, projective_subquotient_trans hu hd⟩

end Submodule
