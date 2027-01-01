/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.Operations

/-! # Linear maps rescaling the parameter and their periods -/

public section

open Submodule

variable {R S M N : Type*} [Semiring R] [CommSemiring S]
    [AddCommMonoid M] [Module R M] [Module S M]
    [AddCommMonoid N] [Module R N] [Module S N] [SMulCommClass S R N]
    {z : S} {c : R}

local notation "I" => Ideal.span (singleton z : Set S)

namespace LinearMap

variable {f : M →ₗ[R] N} (h : ∀ x, f (z • x) = c • z • f x)

include h

theorem map_pow_smul_of_rescale (n : ℕ) (x : M) :
    f (z ^ n • x) = c ^ n • z ^ n • f x := by
  have hs : Function.Semiconj f (z • ·) ((c • ·) ∘ (z • ·)) := h
  have hc : Function.Commute (fun x : N ↦ c • x) (z • ·) := fun x ↦
    (smul_comm z c x).symm
  simpa only [hc.comp_iterate, smul_iterate, Function.comp_apply] using hs.iterate_right n x

/-- Parameter rescaling preserves all powers of the principal ideal. -/
theorem mem_pow_smul_top_of_rescale (n : ℕ) (x : M)
    (hx : x ∈ ((I) ^ n • ⊤ : Submodule S M)) :
    f x ∈ ((I) ^ n • ⊤ : Submodule S N) := by
  rw [Ideal.span_singleton_pow, mem_span_singleton_smul_top_iff] at hx ⊢
  obtain ⟨y, rfl⟩ := hx
  exact ⟨c ^ n • f y, (smul_comm _ _ _).trans (map_pow_smul_of_rescale h n y).symm⟩

end LinearMap

/-- A bijective operator rescaling the parameter by a unit identifies
every level of the two filtrations. -/
theorem LinearEquiv.mem_pow_smul_top_iff_of_rescale {e : M ≃ₗ[R] N} {q : Rˣ}
    (h : ∀ x, e (z • x) = (q : R) • z • e x) (n : ℕ) (x : M) :
    e x ∈ ((I) ^ n • ⊤ : Submodule S N) ↔ x ∈ ((I) ^ n • ⊤ : Submodule S M) := by
  refine ⟨?_, LinearMap.mem_pow_smul_top_of_rescale (f := e.toLinearMap) h n x⟩
  rw [Ideal.span_singleton_pow, mem_span_singleton_smul_top_iff,
    mem_span_singleton_smul_top_iff]
  rintro ⟨y, hy⟩
  refine ⟨e.symm ((↑((q ^ n)⁻¹) : R) • y), e.injective ?_⟩
  rw [← hy, ← LinearEquiv.coe_toLinearMap,
    LinearMap.map_pow_smul_of_rescale (f := e.toLinearMap) h, LinearEquiv.coe_toLinearMap,
    e.apply_symm_apply, smul_comm (z ^ n), ← mul_smul, ← Units.val_pow_eq_pow_val,
    Units.mul_inv, one_smul]

namespace Module.End

variable {f : Module.End R M} {m : ℕ}
    (h : ∀ x, f (z • x) = c • z • f x)

include h in
theorem pow_apply_smul_of_rescale (n : ℕ) (x : M) :
    (f ^ n) (z • x) = c ^ n • z • (f ^ n) x := by
  have hs (k : ℕ) : Function.Semiconj f (fun y ↦ c ^ k • z • y)
      (fun y ↦ c ^ (k + 1) • z • y) := fun y ↦ by
    dsimp only
    rw [map_smul, h, ← mul_smul, pow_succ]
  rw [FunLike.coe_pow_eq_iterate]
  simpa using Function.Semiconj.iterate_left hs n 0 x

/-- An automorphism on the right of a period factorization does not
affect the image of the period. -/
theorem range_pow_eq_range_of_apply {g : Module.End R M} (e : M ≃ₗ[R] M)
    (he : ∀ x, (f ^ m) x = g (e x)) :
    LinearMap.range (f ^ m) = LinearMap.range g := by
  rw [show f ^ m = g.comp e.toLinearMap from LinearMap.ext he, LinearEquiv.range_comp]

/-- An injective factorization of a positive period detects injectivity
of the operator itself. -/
theorem injective_of_pow_apply {g : Module.End R M} (e : M ≃ₗ[R] M)
    (he : ∀ x, (f ^ m) x = g (e x)) (hg : Function.Injective g) (hm : 0 < m) :
    Function.Injective f := by
  apply Module.End.injective_of_iterate_injective hm.ne'
  rw [show f ^ m = g.comp e.toLinearMap from LinearMap.ext he]
  exact hg.comp e.injective

end Module.End

namespace Module.End

variable {R S M : Type*} [CommSemiring R] [CommSemiring S]
    [AddCommMonoid M] [Module R M] [Module S M] {z : S} {c : R}
    {f : Module.End R M} {m : ℕ} (h : ∀ x, f (z • x) = c • z • f x)
    [Algebra R S] [IsScalarTower R S M]
    (hz : IsSMulRegular M z) (hf : Function.Injective f)
    (hp : LinearMap.range (f ^ m) = LinearMap.range (Algebra.lsmul R R M z))

include h hz hf hp in
/-- Dividing one period by the parameter gives an automorphism rescaling
the parameter by the corresponding power of the scalar. -/
theorem exists_equiv_pow_eq_smul_of_range_pow_eq_range_lsmul :
    ∃ e : M ≃ₗ[R] M, (∀ x, (f ^ m) x = z • e x) ∧
      ∀ x, e (z • x) = (c ^ m) • z • e x := by
  have hi : Function.Injective (f ^ m) := by
    rw [FunLike.coe_pow_eq_iterate]
    exact hf.iterate m
  let e := ((LinearEquiv.ofInjective _ hi).trans (LinearEquiv.ofEq _ _ hp)).trans
    (LinearEquiv.ofInjective (Algebra.lsmul R R M z) hz).symm
  have he (x : M) : (f ^ m) x = z • e x := by
    change (f ^ m) x = Algebra.lsmul R R M z (e x)
    dsimp only [e, LinearEquiv.trans_apply]
    erw [LinearEquiv.ofInjective_symm_apply]
    rfl
  refine ⟨e, he, fun x ↦ hz ?_⟩
  dsimp only
  rw [← he, smul_comm z (c ^ m), ← he, pow_apply_smul_of_rescale h]

end Module.End
