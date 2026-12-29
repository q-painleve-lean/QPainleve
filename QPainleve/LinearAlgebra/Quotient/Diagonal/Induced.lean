/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
import TauCeti.Algebra.Module.LinearMap.Index
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.LinearMap.Range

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

private theorem exists_pi_mkQ_comap_equiv (e : N ≃ₗ[K] M) :
    ∃ b : (∀ i, N ⧸ (P i).comap e.toLinearMap) ≃ₗ[K] ∀ i, M ⧸ P i,
      (LinearMap.pi fun i ↦ (P i).mkQ) ∘ₗ e.toLinearMap =
        b.toLinearMap ∘ₗ (LinearMap.pi fun i ↦ ((P i).comap e.toLinearMap).mkQ) := by
  let b := LinearEquiv.piCongrRight fun i ↦
    LinearMap.quotientComapEquivOfSupEqTop e.toLinearMap (P i)
      (by rw [range_eq_top.mpr e.surjective, top_sup_eq])
  refine ⟨b, Eq.symm ?_⟩
  apply LinearMap.ext
  intro x
  funext i
  exact LinearMap.quotientComapEquivOfSupEqTop_mk _ _ _ _

/-- Transport the diagonal across a change of ambient module. -/
theorem index_pi_mkQ_comap_equiv (e : N ≃ₗ[K] M) :
    (LinearMap.pi fun i ↦ ((P i).comap e.toLinearMap).mkQ).index =
      (LinearMap.pi fun i ↦ (P i).mkQ).index := by
  obtain ⟨b, hb⟩ := exists_pi_mkQ_comap_equiv P e
  rw [← index_equiv_comp _ b, ← index_comp_equiv (LinearMap.pi fun i ↦ (P i).mkQ) e, hb]

/-- A linear equivalence matching the steps transports both finite defects and
the index of the diagonal, with no restriction on the size of the family. -/
theorem finite_and_index_pi_mkQ_of_equiv (e : N ≃ₗ[K] M) {Q : ι → Submodule K N}
    (hq : ∀ i, Q i = (P i).comap e.toLinearMap)
    [Module.Finite K (ker (LinearMap.pi fun i ↦ (P i).mkQ))]
    [Module.Finite K ((∀ i, M ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (P i).mkQ))] :
    Module.Finite K (ker (LinearMap.pi fun i ↦ (Q i).mkQ)) ∧
    Module.Finite K ((∀ i, N ⧸ Q i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (Q i).mkQ)) ∧
    (LinearMap.pi fun i ↦ (Q i).mkQ).index = (LinearMap.pi fun i ↦ (P i).mkQ).index := by
  rw [funext hq]
  obtain ⟨b, hb⟩ := exists_pi_mkQ_comap_equiv P e
  have hk := map_ker_eq_ker_of_comp_eq _ e.surjective b.injective hb
  have hr := map_range_eq_range_of_comp_eq _ e.surjective hb
  exact ⟨(Module.Finite.equiv_iff (e.ofSubmodules _ _ hk)).mpr inferInstance,
    (Module.Finite.equiv_iff (Submodule.Quotient.equiv _ _ b hr)).mpr inferInstance,
    index_pi_mkQ_comap_equiv P e⟩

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
