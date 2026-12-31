/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Map
import QPainleve.Algebra.Order.Group.Action

/-! # Finiteness and projectivity of translated intervals -/

public section

open scoped Pointwise

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

variable {N : Type*} [AddCommGroup N] [Module R N]

/-- Mapping both endpoints preserves finite generation by surjectivity on the images. -/
theorem finite_subquotient_map (P Q : Submodule R M) (f : M →ₗ[R] N)
    [Module.Finite R (P.Subquotient Q)] :
    Module.Finite R ((P.map f).Subquotient (Q.map f)) :=
  Module.Finite.of_surjective (Subquotient.map f (le_comap_map f P) (le_comap_map f Q))
    ((Subquotient.map_surjective_iff ..).mpr le_sup_left)

/-- Mapping both endpoints preserves projectivity if the kernel on their sum
lies in the denominator. -/
theorem projective_subquotient_map (P : Submodule R M) {Q : Submodule R M} (f : M →ₗ[R] N)
    (hf : LinearMap.ker f ⊓ (P ⊔ Q) ≤ Q) [Module.Projective R (P.Subquotient Q)] :
    Module.Projective R ((P.map f).Subquotient (Q.map f)) :=
  Module.Projective.of_equiv (Subquotient.mapEquivOfKerLe P f hf)

variable {G : Type*} [Monoid G] [DistribMulAction G M] [SMulCommClass G R M]
    {e : G} {P : Submodule R M} (h : e • P ≤ P) (hi : Set.InjOn (e • · : M → M) ↑P)

include h

/-- Finite generation of the first quotient suffices for every power. -/
theorem finite_subquotient_pow_smul [Module.Finite R (P.Subquotient (e • P))] (k : ℕ) :
    Module.Finite R (P.Subquotient (e ^ k • P)) := by
  have hf := (finite_subquotient_flag (R := R) (fun i ↦ e ^ i • P) k
    (fun i _ ↦ pow_succ_smul_le_pow_smul h i) fun i _ ↦ by
      rw [pow_succ, mul_smul]
      exact finite_subquotient_map P (e • P) (DistribSMul.toLinearMap R M (e ^ i))).2
  rw [show e ^ (0 : ℕ) • P = P by rw [pow_zero, one_smul]] at hf
  exact hf

include hi in
/-- Translating both ends of a nested interval by a power preserves projectivity
when the action preserves the numerator and is injective there. -/
theorem projective_subquotient_pow_smul_pow_smul {Q : Submodule R M} (hq : Q ≤ P)
    [Module.Projective R (P.Subquotient Q)] (k : ℕ) :
    Module.Projective R ((e ^ k • P).Subquotient (e ^ k • Q)) := by
  refine projective_subquotient_map P (Q := Q) (DistribSMul.toLinearMap R M (e ^ k)) ?_
  rw [sup_eq_left.mpr hq, inf_comm]
  apply le_trans (LinearMap.disjoint_ker_iff_injOn.mpr ?_).eq_bot.le bot_le
  change Set.InjOn (e ^ k • · : M → M) ↑P
  simpa only [smul_iterate] using
    hi.iterate (fun x hx ↦ h (smul_mem_pointwise_smul x e P hx)) k

include hi in
/-- Projectivity of the first quotient suffices for every power. -/
theorem projective_subquotient_pow_smul [Module.Projective R (P.Subquotient (e • P))] (k : ℕ) :
    Module.Projective R (P.Subquotient (e ^ k • P)) := by
  have hp := (projective_subquotient_flag (R := R) (fun i ↦ e ^ i • P) k
    (fun i _ ↦ pow_succ_smul_le_pow_smul h i) fun i _ ↦ by
      rw [pow_succ, mul_smul]
      exact projective_subquotient_pow_smul_pow_smul h hi h i).2
  rw [show e ^ (0 : ℕ) • P = P by rw [pow_zero, one_smul]] at hp
  exact hp

end Submodule
