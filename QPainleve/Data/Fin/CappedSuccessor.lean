/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Fin.Basic

/-! # The range of a capped successor on finite ordinals -/

public section

namespace Fin

/-- If the source has at least `r` elements, taking successors capped at `r`
hits every nonzero index in `Fin (r + 1)`. It also hits the last index
when `r = 0`, since the source is nonempty. -/
theorem exists_min_succ_eq {n r : ℕ} (hr : r ≤ n + 1)
    (j : Fin (r + 1)) (hj : j ≠ 0 ∨ j = Fin.last r) :
    ∃ t : Fin (n + 1), (⟨min (t.val + 1) r, by omega⟩ : Fin (r + 1)) = j := by
  refine ⟨⟨j.val - 1, by omega⟩, Fin.ext ?_⟩
  simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last] at hj
  dsimp
  omega

end Fin
