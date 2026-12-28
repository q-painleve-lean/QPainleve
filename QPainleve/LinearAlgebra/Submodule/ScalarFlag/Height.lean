/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.RelativeDimension.Height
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
  simpa only [h.first, h.last] using
    Submodule.lengthIndex_eq_sum_Ico e hl h.monotone h.finite h.finrank_subquotient

/-- The change between two flags extending a common deeper step is
independent of how deep that step was chosen. -/
theorem lengthIndex_eq_neg_sum_shift (e : Fin n ≃ Σ j, Set.Ico (l j) (u j))
    (e' : Fin m ≃ Σ j, Set.Ico (l' j) (u j)) (hl : l ≤ u) (hl' : l' ≤ u)
    (hp : IsScalarFlag T c (fun i ↦ d (e i).1) L P F)
    (hq : IsScalarFlag T' c' (fun i ↦ d (e' i).1) L Q G) :
    lengthIndex Q P = -∑ j, (l' j - l j) * d j := by
  simpa only [hp.last, hq.last] using
    Submodule.lengthIndex_eq_neg_sum_shift e e' hl hl' (hp.first.trans hq.first.symm)
      hp.monotone hq.monotone hp.finite hq.finite hp.finrank_subquotient hq.finrank_subquotient

end Submodule.IsScalarFlag
