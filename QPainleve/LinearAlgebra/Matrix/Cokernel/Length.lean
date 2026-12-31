/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import QPainleve.RingTheory.Length.MaximalIdeal
import Mathlib.LinearAlgebra.Dimension.Localization
import TauCeti.LinearAlgebra.Matrix.BaseChange

/-! # Cokernel length and rank modulo a maximal ideal -/

public section

open scoped TensorProduct

namespace Matrix

variable {m n R : Type*} [Fintype m] [Fintype n]

/-- The cokernel of a matrix over a domain has dimension the number
of rows minus the rank. -/
theorem finrank_coker_mulVecLin {k : Type*} [CommRing k] [IsDomain k] (A : Matrix m n k) :
    Module.finrank k ((m → k) ⧸ LinearMap.range A.mulVecLin) =
      Fintype.card m - A.rank := by
  have h := (LinearMap.range A.mulVecLin).finrank_quotient_add_finrank
  rw [A.finrank_range_mulVecLin, Module.finrank_pi] at h
  exact Nat.eq_sub_of_add_eq h

variable [CommRing R] (A : Matrix m n R) (I : Ideal R) [I.IsMaximal]

/-- The corank of the reduction is the full cokernel length precisely
when the maximal ideal kills the cokernel. This includes rectangular
presentations and requires no finite length hypothesis. -/
theorem length_coker_mulVecLin_eq_card_sub_rank_iff :
    Module.length R ((m → R) ⧸ LinearMap.range A.mulVecLin) =
      ↑(Fintype.card m - (A.map (Ideal.Quotient.mk I)).rank) ↔
      I ≤ Module.annihilator R ((m → R) ⧸ LinearMap.range A.mulVecLin) := by
  classical
  let := Ideal.Quotient.field I
  rw [← Module.length_eq_finrank_quotient_tensor_iff,
    (A.cokernelBaseChangeEquiv (S := R ⧸ I)).finrank_eq, finrank_coker_mulVecLin]
  rfl

end Matrix
