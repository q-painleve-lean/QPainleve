/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
import TauCeti.Algebra.Module.LinearMap.Index

/-! # Index of the diagonal induced on a submodule -/

public section

open LinearMap Module

namespace Submodule

variable {ι K M N : Type*} [Ring K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (P : ι → Submodule K M)

/-- Index of the diagonal on a submodule with its induced family of steps.
Use as a numerical invariant when the kernel and cokernel are finite dimensional. -/
noncomputable def diagonalIndex (S : Submodule K M) : ℤ :=
  (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ).index

theorem diagonalIndex_def (S : Submodule K M) :
    diagonalIndex P S = (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ).index := by rfl

/-- Transport the diagonal across a change of ambient module. -/
theorem index_pi_mkQ_comap_equiv (e : N ≃ₗ[K] M) :
    (LinearMap.pi fun i ↦ ((P i).comap e.toLinearMap).mkQ).index =
      (LinearMap.pi fun i ↦ (P i).mkQ).index := by
  let b := LinearEquiv.piCongrRight fun i ↦
    LinearMap.quotientComapEquivOfSupEqTop e.toLinearMap (P i)
      (by rw [range_eq_top.mpr e.surjective, top_sup_eq])
  rw [← index_equiv_comp _ b, ← index_comp_equiv (LinearMap.pi fun i ↦ (P i).mkQ) e]
  congr 1
  apply LinearMap.ext
  intro x
  funext i
  exact LinearMap.quotientComapEquivOfSupEqTop_mk _ _ _ _

/-- Pulling the steps back along an injection computes the index of the
image with its induced steps, without choosing an inverse on the ambient space. -/
theorem diagonalIndex_range_of_injective {f : N →ₗ[K] M} (hf : Function.Injective f) :
    diagonalIndex P (LinearMap.range f) = (LinearMap.pi fun i ↦ ((P i).comap f).mkQ).index := by
  rw [diagonalIndex_def]
  exact (index_pi_mkQ_comap_equiv _ (LinearEquiv.ofInjective f hf)).symm

@[simp] theorem diagonalIndex_top :
    diagonalIndex P ⊤ = (LinearMap.pi fun i ↦ (P i).mkQ).index := by
  rw [diagonalIndex_def]
  exact index_pi_mkQ_comap_equiv P topEquiv

@[simp] theorem diagonalIndex_bot : diagonalIndex P ⊥ = 0 := by
  rw [diagonalIndex_def]
  nontriviality K
  rw [index_eq_finrank_sub, finrank_zero_of_subsingleton,
    finrank_zero_of_subsingleton, sub_self]

end Submodule
