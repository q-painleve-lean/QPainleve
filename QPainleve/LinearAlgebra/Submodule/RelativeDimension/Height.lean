/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.BigOperators.Fintype.Interval
public import QPainleve.LinearAlgebra.Submodule.RelativeDimension.Flag

/-! # Counting the dimensions of labelled flags -/

public section

open Module

namespace Submodule

variable {K M J : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] [Fintype J]
    {n m : ℕ} {d : J → ℕ}
    {F : Fin (n + 1) → Submodule K M} {G : Fin (m + 1) → Submodule K M}
    {l l' u : J → ℤ}

/-- Count the dimensions in a monotone flag with one grade for each
labelled height, in any order. -/
theorem lengthIndex_eq_sum_Ico (e : Fin n ≃ Σ j, Set.Ico (l j) (u j)) (hl : l ≤ u)
    (hm : Monotone F) (hf : ∀ i : Fin n, Module.Finite K ((F i.succ).Subquotient (F i.castSucc)))
    (hr : ∀ i : Fin n, finrank K ((F i.succ).Subquotient (F i.castSucc)) = d (e i).1) :
    lengthIndex (F (Fin.last n)) (F 0) = ∑ j, (u j - l j) * d j := by
  rw [lengthIndex_eq_sum_finrank hm hf]
  simp_rw [hr]
  simpa only [zsmul_eq_mul, Int.cast_id] using Fintype.sum_equiv_sigma_Ico e hl (fun j ↦ (d j : ℤ))

/-- The change of upper endpoints counts a signed shift of the lower heights.
The flags need only start at the same submodule. -/
theorem lengthIndex_eq_neg_sum_shift (e : Fin n ≃ Σ j, Set.Ico (l j) (u j))
    (e' : Fin m ≃ Σ j, Set.Ico (l' j) (u j)) (hl : l ≤ u) (hl' : l' ≤ u)
    (he : F 0 = G 0) (hm : Monotone F) (hm' : Monotone G)
    (hf : ∀ i : Fin n, Module.Finite K ((F i.succ).Subquotient (F i.castSucc)))
    (hg : ∀ i : Fin m, Module.Finite K ((G i.succ).Subquotient (G i.castSucc)))
    (hr : ∀ i : Fin n, finrank K ((F i.succ).Subquotient (F i.castSucc)) = d (e i).1)
    (hr' : ∀ i : Fin m, finrank K ((G i.succ).Subquotient (G i.castSucc)) = d (e' i).1) :
    lengthIndex (G (Fin.last m)) (F (Fin.last n)) = -∑ j, (l' j - l j) * d j := by
  have hp := Commensurable.of_flag hm hf
  have hq := Commensurable.of_flag hm' hg
  rw [he] at hp
  rw [← hq.symm.lengthIndex_add_lengthIndex hp, ← neg_lengthIndex (F (Fin.last n)) (G 0),
    lengthIndex_eq_sum_Ico e' hl' hm' hg hr', ← he, lengthIndex_eq_sum_Ico e hl hm hf hr,
    ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← sub_mul, sub_sub_sub_cancel_left, ← neg_sub (l' j), neg_mul]

end Submodule
