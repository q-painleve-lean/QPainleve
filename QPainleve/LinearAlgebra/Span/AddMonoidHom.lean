/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Span.AddMonoidHom

/-! # Testing vanishing on generators -/

public section

/-- An additive map respecting scalar multiplication along a function vanishes
if and only if it vanishes on a spanning set. -/
theorem AddMonoidHom.eq_zero_iff_of_span_eq_top
    {A B M N : Type*} [Semiring A] [AddCommMonoid M] [Module A M]
    [AddMonoid N] [SMulZeroClass B N] {σ : A → B} (g : M →+ N)
    (h : ∀ a : A, ∀ m, g (a • m) = σ a • g m) {s : Set M} (hs : Submodule.span A s = ⊤) :
    g = 0 ↔ ∀ m ∈ s, g m = 0 := by
  refine ⟨fun hg m _ ↦ by rw [hg, zero_apply], fun hz ↦ ?_⟩
  exact AddMonoidHom.ext_of_span_eq_top hs fun a m hm ↦ by
    rw [h, hz m hm, smul_zero, zero_apply]
