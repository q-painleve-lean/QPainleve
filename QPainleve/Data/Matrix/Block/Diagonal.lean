/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.Group.Pi.Units

/-! # Units of block diagonal matrices -/

public section

namespace Matrix

variable {ι : Type*}

/-- A block diagonal sum of units is a unit. -/
theorem isUnit_blockDiagonal' {r : ι → Type*} {S : Type*} [Semiring S]
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    (D : ∀ i, Matrix (r i) (r i) S) (h : ∀ i, IsUnit (D i)) :
    IsUnit (blockDiagonal' D) := by
  rw [← blockDiagonal'RingHom_apply]
  exact IsUnit.map _ (Pi.isUnit_iff.mpr h)

end Matrix
