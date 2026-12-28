/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Finite generation in finitely supported coordinates -/

public section

/-- With nontrivial finite coefficients, finite generation is equivalent to
finiteness of the set indexing the coordinates. -/
theorem LinearEquiv.finite_iff_of_finsupp {J R W V : Type*} [Semiring R]
    [AddCommMonoid W] [Module R W] [AddCommMonoid V] [Module R V]
    [Nontrivial V] [Module.Finite R V] (f : W ≃ₗ[R] (J →₀ V)) :
    Module.Finite R W ↔ Finite J := by
  rw [Module.Finite.equiv_iff f, Module.finite_finsupp_iff]
  simp only [not_subsingleton V, false_or, show Module.Finite R V from inferInstance, true_and]
  exact or_iff_right_of_imp fun _ ↦ by infer_instance
