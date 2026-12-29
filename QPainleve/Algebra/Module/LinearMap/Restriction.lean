/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.SnakeLemma

/-! # Kernels, cokernels and index of a linear map restricted to a preimage -/

public section

open Submodule Module

universe v

namespace LinearMap

section

variable {R : Type*} [Semiring R] {T M W : Type*} [Semiring T] [AddCommMonoid M] [Module R M]
    [AddCommMonoid W] [Module T W] {σ : R →+* T}
    (p : M →ₛₗ[σ] W) (S : Submodule T W)

/-- Restricting the target to a submodule and the source to its inverse image preserves
the kernel, by forgetting membership in the inverse image. -/
def kerSubmoduleComapEquiv : ker (p.submoduleComap S) ≃ₗ[R] ker p :=
  (LinearEquiv.ofEq _ _ (p.ker_submoduleComap S)).trans
    (Submodule.submoduleOfEquivOfLe p.ker_le_comap)

@[simp] theorem coe_kerSubmoduleComapEquiv_apply (x : ker (p.submoduleComap S)) :
    (kerSubmoduleComapEquiv p S x).val = x.val.val := (rfl)

@[simp] theorem coe_kerSubmoduleComapEquiv_symm_apply (x : ker p) :
    ((kerSubmoduleComapEquiv p S).symm x).val.val = x.val := (rfl)

end

/-- Restricting the source to the full preimage makes the canonical
sequence of cokernels short exact. The injection at the left can fail
for a smaller source submodule. -/
theorem shortExact_cokernels_of_comap_eq {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} {P : Submodule R M} {Q : Submodule R N} (h : P = Q.comap f) :
    let r := f.restrict (p := P) (q := Q) fun _ hx ↦ h.le hx
    let g := P.mapQ Q f h.le
    let i := (range r).mapQ (range f) Q.subtype (range_le_comap_range_of_comp_eq
      (show Q.subtype ∘ₗ r = f ∘ₗ P.subtype from rfl))
    let p := (range f).mapQ (range g) Q.mkQ (range_le_comap_range_of_comp_eq
      (show Q.mkQ ∘ₗ f = g ∘ₗ P.mkQ from rfl))
    Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p := by
  subst P
  let P := Q.comap f
  let r := f.submoduleComap Q
  let g := P.mapQ Q f le_rfl
  have h₁ : Q.subtype ∘ₗ r = f ∘ₗ P.subtype := rfl
  have h₂ : Q.mkQ ∘ₗ f = g ∘ₗ P.mkQ := rfl
  exact ⟨(mapQ_injective_iff _ _ _ _).mpr (range_submoduleComap f Q).ge,
    (exact_subtype_mkQ Q).mapQ_range P.mkQ_surjective h₁ h₂,
    mapQ_surjective _ _ _ _ Q.mkQ_surjective⟩

/-- Restricting a linear map to the full preimage of a submodule and passing to
the quotient preserve finiteness of the kernel and cokernel. The two indices
add to the original index. -/
theorem finite_and_index_restrict_mapQ {K M : Type*} {N : Type v}
    [Ring K] [StrongRankCondition K] [HasRankNullity.{v} K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {f : M →ₗ[K] N} {P : Submodule K M} {Q : Submodule K N} (h : P = Q.comap f)
    [Module.Finite K (ker f)] [IsNoetherian K (N ⧸ range f)] :
    let r := f.restrict (p := P) (q := Q) fun _ hx ↦ h.le hx
    let g := P.mapQ Q f h.le
    Module.Finite K (ker r) ∧ Module.Finite K (Q ⧸ range r) ∧
      Module.Finite K (ker g) ∧ Module.Finite K ((N ⧸ Q) ⧸ range g) ∧
      f.index = r.index + g.index := by
  subst P
  let P := Q.comap f
  let r := f.submoduleComap Q
  let g := P.mapQ Q f le_rfl
  have hg : ker g = ⊥ := ker_eq_bot.mpr ((mapQ_injective_iff P Q f le_rfl).mpr le_rfl)
  obtain ⟨hi, he, hs⟩ := shortExact_cokernels_of_comap_eq (f := f) (Q := Q) rfl
  let e := kerSubmoduleComapEquiv f Q
  refine ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
    Module.Finite.of_injective _ hi, ?_, Module.Finite.of_surjective _ hs, ?_⟩
  · change Module.Finite K (ker g)
    rw [hg]
    infer_instance
  · change f.index = r.index + g.index
    have hc : finrank K (N ⧸ range f) =
        finrank K (Q ⧸ range r) + finrank K ((N ⧸ Q) ⧸ range g) :=
      he.finrank_eq_add hi hs
    rw [index_eq_finrank_sub, index_eq_finrank_sub, index_eq_finrank_sub, hg, e.finrank_eq,
      finrank_bot, hc]
    omega

end LinearMap
