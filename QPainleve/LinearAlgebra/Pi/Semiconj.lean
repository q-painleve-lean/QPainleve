/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Pi

/-! # Semiconjugacy on individual blocks of a linear map -/

public section

/-- A map intertwining two coordinatewise actions intertwines them on
each block as long as the source action preserves zero. -/
theorem Function.Semiconj.block {R ι κ : Type*} [Semiring R] [DecidableEq ι]
    {M : ι → Type*} {N : κ → Type*}
    [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    {B : (∀ j, M j) →ₗ[R] (∀ i, N i)} {f : ∀ j, M j → M j} {g : ∀ i, N i → N i}
    (h : Function.Semiconj B (fun x j ↦ f j (x j)) (fun y i ↦ g i (y i)))
    (hf : ∀ j, f j 0 = 0) (i : κ) (j : ι) :
    Function.Semiconj (LinearMap.proj i ∘ₗ B ∘ₗ LinearMap.single R M j) (f j) (g i) := by
  intro x
  exact congrFun ((congrArg B (Pi.single_op f hf j x)).trans (h (Pi.single j x))) i
