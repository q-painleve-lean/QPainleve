/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.Operations
import QPainleve.Algebra.Module.LinearMap.Factor

/-! # Linear maps rescaling the parameter and their periods -/

public section

open Submodule

section

variable {R S M N : Type*} [Monoid R] [Monoid S]
    [MulAction S M] [MulAction R N] [MulAction S N] [SMulCommClass S R N]
    {z : S} {c : R} {f : M → N} (h : ∀ x, f (z • x) = c • z • f x)

include h

theorem Function.map_pow_smul_of_rescale (n : ℕ) (x : M) :
    f (z ^ n • x) = c ^ n • z ^ n • f x := by
  have hs : Function.Semiconj f (z • ·) ((c • ·) ∘ (z • ·)) := h
  have hc : Function.Commute (fun x : N ↦ c • x) (z • ·) := fun x ↦
    (smul_comm z c x).symm
  simpa only [hc.comp_iterate, smul_iterate, Function.comp_apply] using hs.iterate_right n x

end

section

variable {R S M N : Type*} [Monoid R] [CommSemiring S]
    [AddCommMonoid M] [Module S M] [AddCommMonoid N] [MulAction R N] [Module S N]
    [SMulCommClass S R N] {z : S} {c : R}

local notation "I" => Ideal.span (singleton z : Set S)

variable {f : M → N} (h : ∀ x, f (z • x) = c • z • f x)

include h in
/-- Parameter rescaling preserves all powers of the principal ideal. -/
theorem Function.mem_pow_smul_top_of_rescale (n : ℕ) (x : M)
    (hx : x ∈ ((I) ^ n • ⊤ : Submodule S M)) :
    f x ∈ ((I) ^ n • ⊤ : Submodule S N) := by
  rw [Ideal.span_singleton_pow, mem_span_singleton_smul_top_iff] at hx ⊢
  obtain ⟨y, rfl⟩ := hx
  exact ⟨c ^ n • f y, (smul_comm _ _ _).trans (Function.map_pow_smul_of_rescale h n y).symm⟩

/-- A bijective operator rescaling the parameter by a unit identifies
every level of the two filtrations. -/
theorem Equiv.mem_pow_smul_top_iff_of_rescale {e : M ≃ N} {q : Rˣ}
    (h : ∀ x, e (z • x) = (q : R) • z • e x) (n : ℕ) (x : M) :
    e x ∈ ((I) ^ n • ⊤ : Submodule S N) ↔ x ∈ ((I) ^ n • ⊤ : Submodule S M) := by
  refine ⟨?_, Function.mem_pow_smul_top_of_rescale (f := e) h n x⟩
  rw [Ideal.span_singleton_pow, mem_span_singleton_smul_top_iff,
    mem_span_singleton_smul_top_iff]
  rintro ⟨y, hy⟩
  refine ⟨e.symm ((↑((q ^ n)⁻¹) : R) • y), e.injective ?_⟩
  rw [← hy, Function.map_pow_smul_of_rescale (f := e) h,
    e.apply_symm_apply, smul_comm (z ^ n), ← mul_smul, ← Units.val_pow_eq_pow_val,
    Units.mul_inv, one_smul]

end

namespace Module.End

theorem pow_apply_smul_of_rescale {R S M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [SMul S M] {z : S} {c : R} {f : Module.End R M}
    (h : ∀ x, f (z • x) = c • z • f x) (n : ℕ) (x : M) :
    (f ^ n) (z • x) = c ^ n • z • (f ^ n) x := by
  have hs (k : ℕ) : Function.Semiconj f (fun y ↦ c ^ k • z • y)
      (fun y ↦ c ^ (k + 1) • z • y) := fun y ↦ by
    dsimp only
    rw [map_smul, h, ← mul_smul, pow_succ]
  rw [FunLike.coe_pow_eq_iterate]
  simpa using Function.Semiconj.iterate_left hs n 0 x

variable {R S M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [DistribSMul S M] [SMulCommClass S R M] {z : S} {c : R} {f : Module.End R M} {m : ℕ}
    (h : ∀ x, f (z • x) = c • z • f x)
    (hz : IsSMulRegular M z) (hf : Function.Injective f)

variable (hp : LinearMap.range (f ^ m) = LinearMap.range (DistribSMul.toLinearMap R M z))

include h hz hf hp in
/-- Dividing one period by the parameter gives an automorphism rescaling
the parameter by the corresponding power of the scalar. -/
theorem exists_equiv_pow_eq_smul_of_range_pow_eq_range_lsmul :
    ∃ e : M ≃ₗ[R] M, (∀ x, (f ^ m) x = z • e x) ∧
      ∀ x, e (z • x) = (c ^ m) • z • e x := by
  have hi : Function.Injective (f ^ m) := by
    rw [FunLike.coe_pow_eq_iterate]
    exact hf.iterate m
  obtain ⟨g, ⟨hg, hcomp⟩, -⟩ := (LinearMap.existsUnique_bijective_comp_eq_iff_range_eq
    (RingHom.id R) (f ^ m) (DistribSMul.toLinearMap R M z) hz hi).mpr
      (by rw [← LinearMap.coe_range, ← LinearMap.coe_range, hp])
  let e := LinearEquiv.ofBijective g hg
  have he (x : M) : (f ^ m) x = z • e x := (LinearMap.congr_fun hcomp x).symm
  refine ⟨e, he, fun x ↦ hz ?_⟩
  dsimp only
  rw [← he, smul_comm z (c ^ m), ← he, pow_apply_smul_of_rescale h]

end Module.End
