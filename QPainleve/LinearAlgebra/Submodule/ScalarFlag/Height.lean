/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.BigOperators.Fintype.Interval
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Length

/-! # The change of a cut in a labelled scalar flag -/

public section

namespace Submodule.IsScalarFlag

variable {K M J : Type*} [Field K] [AddCommGroup M] [Module K M] [Fintype J]
    {n m : ℕ} {T T' : Module.End K M} {c : Fin n → K} {c' : Fin m → K}
    {d : J → ℕ} {L P Q : Submodule K M}
    {F : Fin (n + 1) → Submodule K M} {G : Fin (m + 1) → Submodule K M}
    {l l' u : J → ℤ}

/-- An interval with one factor of multiplicity `d j` for each occurrence
of label `j` has the indicated relative dimension. Its order and scalar
values play no role in this computation. -/
theorem lengthIndex_eq_sum_Ico (e : Fin n ≃ Σ j, Set.Ico (l j) (u j)) (hl : l ≤ u)
    (h : IsScalarFlag T c (fun i ↦ d (e i).1) L P F) :
    lengthIndex P L = ∑ j, (u j - l j) * d j := by
  rw [h.lengthIndex_eq_sum]
  simpa only [zsmul_eq_mul, Int.cast_id] using Fintype.sum_equiv_sigma_Ico e hl (fun j ↦ (d j : ℤ))

/-- The change between two flags extending a common deeper step is
independent of how deep that step was chosen. -/
theorem lengthIndex_eq_neg_sum_shift (e : Fin n ≃ Σ j, Set.Ico (l j) (u j))
    (e' : Fin m ≃ Σ j, Set.Ico (l' j) (u j)) (hl : l ≤ u) (hl' : l' ≤ u)
    (hp : IsScalarFlag T c (fun i ↦ d (e i).1) L P F)
    (hq : IsScalarFlag T' c' (fun i ↦ d (e' i).1) L Q G) :
    lengthIndex Q P = -∑ j, (l' j - l j) * d j := by
  rw [← hq.commensurable.symm.lengthIndex_add_lengthIndex hp.commensurable,
    ← neg_lengthIndex P L, hq.lengthIndex_eq_sum_Ico e' hl', hp.lengthIndex_eq_sum_Ico e hl,
    ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← sub_mul, sub_sub_sub_cancel_left, ← neg_sub (l' j), neg_mul]

end Submodule.IsScalarFlag
