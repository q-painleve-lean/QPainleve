/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
import QPainleve.Data.Set.Function

/-!
# Coordinatewise equivalences on products of modules
-/

public section

namespace LinearEquiv

variable {I R : Type*} [Semiring R] {V W : I → Type*}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
  [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]

/-- Coordinatewise equivalences preserve and reflect vanishing on the prescribed
set of indices. This includes the tails corresponding to regular lattices and their shifts. -/
theorem bijOn_piCongrRight_zero (e : ∀ i, V i ≃ₗ[R] W i) (s : Set I) :
    Set.BijOn (LinearEquiv.piCongrRight e) {x | ∀ i ∈ s, x i = 0} {y | ∀ i ∈ s, y i = 0} := by
  apply Equiv.bijOn_piCongrRight (fun i ↦ (e i).toEquiv) s (fun _ ↦ {0}) (fun _ ↦ {0})
  intro i _
  exact (e i).toEquiv.bijOn fun x ↦ by simp

end LinearEquiv
