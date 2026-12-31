/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
import QPainleve.LinearAlgebra.Pi.Projection
import TauCeti.Algebra.Module.LinearMap.Index
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.Pi

/-! # Dropping trivial rows from a diagonal

Restriction along an injection retaining all nontrivial rows identifies
the two targets, even when there are infinitely many trivial rows.
-/

public section

open Function

namespace LinearMap

variable {ι J R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P : J → Type*} [∀ j, AddCommGroup (P j)] [∀ j, Module R (P j)]
    (a : ∀ j, M →ₗ[R] P j) {v : ι → J} (hv : Injective v)
    (ht : ∀ j ∉ Set.range v, Subsingleton (P j))

local notation "D" => LinearMap.pi fun j ↦ a j
local notation "E" => LinearMap.pi fun i ↦ a (v i)

include hv ht

/-- Deleting rows with zero target preserves the kernel as a submodule,
the finiteness of the cokernel and the index over any ring. -/
theorem ker_eq_and_finite_cokernel_iff_and_index_pi_of_injective :
    ker E = ker D ∧
    (Module.Finite R ((∀ i, P (v i)) ⧸ range E) ↔
      Module.Finite R ((∀ j, P j) ⧸ range D)) ∧ (E).index = (D).index := by
  let e : (∀ j, P j) ≃ₗ[R] (∀ i, P (v i)) :=
    LinearEquiv.piRestrictSetOfSubsingleton R P ht ≪≫ₗ
      (LinearEquiv.piCongrLeft R (fun j : Set.range v ↦ P j)
        (Equiv.ofInjective v hv)).symm
  have he : e.toLinearMap.comp (D) = (E) := by
    apply LinearMap.ext
    intro x
    funext i
    erw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      LinearEquiv.piCongrLeft_symm_apply, LinearEquiv.piRestrictSetOfSubsingleton_apply]
    rfl
  refine ⟨?_, (Module.Finite.equiv_iff
    (cokerEquivOfComp (g := E) (LinearEquiv.refl R M) e he)).symm, ?_⟩
  · rw [← he]
    exact e.ker_comp _
  · rw [← he, index_equiv_comp]

end LinearMap
