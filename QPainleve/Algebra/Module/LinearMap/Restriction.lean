/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.SnakeLemma

/-! # Cokernels and index of a linear map restricted to a preimage -/

public section

open Submodule Module

universe v

namespace LinearMap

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
  let e : ker r ≃ₗ[K] ker f :=
    LinearEquiv.ofEq _ _ (ker_submoduleComap f Q) ≪≫ₗ
      submoduleOfEquivOfLe (show ker f ≤ P from f.ker_le_comap)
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
