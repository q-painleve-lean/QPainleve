/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Matrix.Basic

/-! # Equality of matrices by rectangular blocks -/

public section

namespace Matrix

variable {ι κ A : Type*} {m : ι → Type*} {n : κ → Type*}

/-- Two matrices on dependent sums agree exactly when all their rectangular blocks agree. -/
theorem eq_iff_submatrix_eq {X Y : Matrix (Σ i, m i) (Σ j, n j) A} :
    X = Y ↔ ∀ i j, X.submatrix (Sigma.mk i) (Sigma.mk j) =
      Y.submatrix (Sigma.mk i) (Sigma.mk j) := by
  constructor
  · rintro rfl i j
    rfl
  · intro h
    ext ⟨i, s⟩ ⟨j, t⟩
    exact Matrix.ext_iff.mpr (h i j) s t

end Matrix
