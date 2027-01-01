/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Basic.ExistsUnique
import Mathlib.Tactic.ByContra

/-! # Uniqueness and simultaneous predicates -/

public section

namespace QPainleve

/-- If a sufficient test can fail at only one index and is necessary for
simultaneous success, it is necessary at each index separately. -/
theorem iff_of_forall_of_unique_exception {ι : Sort*} {P Q : ι → Prop}
    (hall : (∀ i, P i) → ∀ i, Q i) (hs : ∀ i, Q i → P i)
    (hu : ∀ i j, ¬ Q i → ¬ Q j → i = j) (i : ι) : P i ↔ Q i := by
  refine ⟨fun hi ↦ ?_, hs i⟩
  by_contra h
  apply h
  refine hall (fun j ↦ ?_) i
  by_cases hj : Q j
  · exact hs j hj
  · exact hu i j h hj ▸ hi

/-- When at most one witness satisfies `Q`, existence for each individual
test gives a unique witness passing all tests in a nonempty family. -/
theorem existsUnique_forall_of_subsingleton {X Y : Sort*} [Nonempty Y]
    {Q : X → Prop} {T : X → Y → Prop}
    (hu : ∀ x y, Q x → Q y → x = y) (h : ∀ j, ∃ x, Q x ∧ T x j) :
    ∃! x, Q x ∧ ∀ j, T x j := by
  obtain ⟨j⟩ := ‹Nonempty Y›
  obtain ⟨x, hx, _⟩ := h j
  refine ⟨x, ⟨hx, fun l ↦ ?_⟩, fun y hy ↦ hu y x hy.1 hx⟩
  obtain ⟨y, hy, ht⟩ := h l
  exact hu y x hy hx ▸ ht

end QPainleve
