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

/-- A condition constant on the witnesses of `P` can be moved outside the
unique existence quantifier. -/
theorem existsUnique_and_iff {α : Sort*} {P Q : α → Prop} {A : Prop}
    (h : ∀ x, P x → (Q x ↔ A)) :
    (∃! x, P x ∧ Q x) ↔ (∃! x, P x) ∧ A := by
  constructor
  · rintro ⟨x, ⟨hx, hq⟩, hu⟩
    have ha := (h x hx).mp hq
    exact ⟨⟨x, hx, fun y hy ↦ hu y ⟨hy, (h y hy).mpr ha⟩⟩, ha⟩
  · rintro ⟨⟨x, hx, hu⟩, ha⟩
    exact ⟨x, ⟨hx, (h x hx).mpr ha⟩, fun y hy ↦ hu y hy.1⟩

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

end QPainleve
