/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.Monotone.Defs

/-! # Extending families of antitone functions -/

public section

/-- Extending a family of antitone functions by antitone fallback functions
preserves antitonicity at each index. -/
theorem Function.antitone_extend {α β γ δ : Type*} [Preorder γ] [Preorder δ]
    (v : α → β) {P : α → γ → δ} {Q : β → γ → δ}
    (hp : ∀ i, Antitone (P i)) (hq : ∀ j, Antitone (Q j)) (j : β) :
    Antitone (Function.extend v P Q j) := by
  classical
  rw [Function.extend_def]
  split
  · exact hp _
  · exact hq _
