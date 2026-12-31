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
import QPainleve.LinearAlgebra.Quotient.Pi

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

/-- Pulling a family back along a surjection preserves and reflects
surjectivity of the simultaneous quotient map. -/
theorem surjective_pi_mkQ_comap_iff_of_surjective {f : N →ₗ[K] M}
    (hf : Function.Surjective f) :
    Function.Surjective (LinearMap.pi fun i ↦ ((P i).comap f).mkQ) ↔
      Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ) := by
  obtain ⟨b, hb⟩ := exists_pi_mkQ_comap_equiv P f
    (fun _ ↦ by rw [LinearMap.range_eq_top.mpr hf, top_sup_eq])
  rw [← Function.Surjective.of_comp_iff' b.bijective, ← Function.Surjective.of_comp_iff _ hf]
  exact iff_of_eq (congrArg Function.Surjective (congrArg DFunLike.coe hb.symm))

/-- Transport the diagonal across a change of ambient module. -/
theorem index_pi_mkQ_comap_equiv (e : N ≃ₗ[K] M) :
    (LinearMap.pi fun i ↦ ((P i).comap e.toLinearMap).mkQ).index =
      (LinearMap.pi fun i ↦ (P i).mkQ).index := by
  obtain ⟨b, hb⟩ := exists_pi_mkQ_comap_equiv P e.toLinearMap
    (fun _ ↦ by rw [LinearMap.range_eq_top.mpr e.surjective, top_sup_eq])
  rw [← index_equiv_comp _ b, ← index_comp_equiv (LinearMap.pi fun i ↦ (P i).mkQ) e, hb]

/-- A linear equivalence matching the steps transports both finite defects and
the index of the diagonal, with no restriction on the size of the family. -/
theorem finite_iff_and_index_pi_mkQ_of_equiv (e : N ≃ₗ[K] M) {Q : ι → Submodule K N}
    (hq : ∀ i, Q i = (P i).comap e.toLinearMap) :
    (Module.Finite K (ker (LinearMap.pi fun i ↦ (Q i).mkQ)) ∧
      Module.Finite K ((∀ i, N ⧸ Q i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (Q i).mkQ)) ↔
      Module.Finite K (ker (LinearMap.pi fun i ↦ (P i).mkQ)) ∧
      Module.Finite K ((∀ i, M ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (P i).mkQ))) ∧
    (LinearMap.pi fun i ↦ (Q i).mkQ).index = (LinearMap.pi fun i ↦ (P i).mkQ).index := by
  rw [funext hq]
  obtain ⟨b, hb⟩ := exists_pi_mkQ_comap_equiv P e.toLinearMap
    (fun _ ↦ by rw [LinearMap.range_eq_top.mpr e.surjective, top_sup_eq])
  have hk := map_ker_eq_ker_of_comp_eq _ e.surjective b.injective hb
  have hr := map_range_eq_range_of_comp_eq _ e.surjective hb
  exact ⟨and_congr (Module.Finite.equiv_iff (e.ofSubmodules _ _ hk))
      (Module.Finite.equiv_iff (Submodule.Quotient.equiv _ _ b hr)),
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
