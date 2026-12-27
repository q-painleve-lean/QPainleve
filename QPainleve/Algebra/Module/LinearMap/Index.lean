/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
public import Mathlib.LinearAlgebra.Prod
import TauCeti.Algebra.Module.SnakeLemma

/-!
# Index of a linear map on a binary product

A finite extra family of variables can change both kernel and cokernel.
Its effect on the index is independent of its map into the equations.
-/

public section

open Function Module Submodule

namespace LinearMap

section Ring

variable {K A H U : Type*} [Ring K] [AddCommGroup A] [Module K A]
    [AddCommGroup H] [Module K H] [AddCommGroup U] [Module K U]
    (r : A →ₗ[K] U) (t : H →ₗ[K] U)

/-- The cokernel of an enlarged source is a quotient of the original cokernel. -/
theorem finite_quotient_range_coprod [Module.Finite K (U ⧸ range r)] :
    Module.Finite K (U ⧸ range (r.coprod t)) := by
  rw [range_coprod]
  exact Module.Finite.of_surjective _ (Submodule.factor_surjective
    (show range r ≤ range r ⊔ range t from le_sup_left))

end Ring

section DivisionRing

variable {K A H U : Type*} [DivisionRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup H] [Module K H] [AddCommGroup U] [Module K U]
    (r : A →ₗ[K] U) (t : H →ₗ[K] U)

private theorem exact_id_zero :
    Exact (LinearMap.id : U →ₗ[K] U) (0 : U →ₗ[K] PUnit.{1}) := by
  exact (LinearMap.exact_zero_iff_surjective _ _).mpr Function.surjective_id

/-- Adding a finite space to the source of a linear map with finite kernel
preserves finiteness of the kernel. -/
theorem finite_ker_coprod [FiniteDimensional K (ker r)] [FiniteDimensional K H] :
    FiniteDimensional K (ker (r.coprod t)) := by
  exact finiteDimensional_ker₂_of_finiteDimensional_ker₁₃
    (i₁ := r) (i₂ := r.coprod t) (g₁ := LinearMap.id) (g₂ := 0)
    (i₃ := (0 : H →ₗ[K] PUnit.{1})) Exact.inl_snd
    (show Injective (LinearMap.id : U →ₗ[K] U) from injective_id) (by simp) (by simp)

end DivisionRing

variable {K A H U : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup H] [Module K H] [AddCommGroup U] [Module K U]
    (r : A →ₗ[K] U) (t : H →ₗ[K] U)

/-- The extra domain contributes exactly its dimension to the index. The map
out of it can be arbitrary, including zero and maps landing in the old range. -/
theorem index_coprod [FiniteDimensional K (ker r)] [FiniteDimensional K (U ⧸ range r)]
    [FiniteDimensional K H] :
    (r.coprod t).index = r.index + finrank K H := by
  have he := index_eq_add_of_exact (i₁ := r) (i₂ := r.coprod t)
    (i₃ := (0 : H →ₗ[K] PUnit.{1})) Exact.inl_snd exact_id_zero inl_injective snd_surjective
    (show Injective (LinearMap.id : U →ₗ[K] U) from injective_id)
    (fun y ↦ ⟨0, Subsingleton.elim _ y⟩)
    (by simp) (by simp)
  simpa [finrank_eq_zero_of_subsingleton] using he

end LinearMap
