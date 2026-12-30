/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import Mathlib.Tactic.ByContra

/-! # Predicates with at most one exception -/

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

end QPainleve
