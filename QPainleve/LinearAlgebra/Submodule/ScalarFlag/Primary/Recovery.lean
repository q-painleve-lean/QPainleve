/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Primary.Restriction

/-! # Recovery of every stage from primary components -/

public section

namespace Submodule

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {P Q : Submodule R M}
    {F : Fin (n + 1) → Submodule R M}
    {a : ι → R} {b : Fin n → ι}
    (hu : Pairwise fun i j ↦ IsUnit (a i - a j)) (hn : ∀ i, IsNilpotent (c i - a (b i)))

include hu hn

/-- A label in one cluster is separated by a unit from the centre of
any other cluster. -/
private theorem isUnit_sub_of_ne_block {i : Fin n} {j : ι} (h : b i ≠ j) :
    IsUnit (c i - a j) := by
  rw [← sub_add_sub_cancel (c i) (a (b i)) (a j)]
  exact (hn i).isUnit_add_right_of_commute (hu h) (Commute.all _ _)

namespace IsScalarFlag

variable (H : IsScalarFlag T c d Q P F)
    (hQ : ∀ j, Q ≤ Q.map (T - a j • (1 : Module.End R M)) ⊔ T.maxGenEigenspace (a j))

include H hQ

/-- Keep the steps assigned to one primary component with their
original scalars and ranks. All other steps are stationary. -/
theorem primary [DecidableEq ι] (j : ι) :
    IsScalarFlag T c (fun i ↦ if b i = j then d i else 0)
      (Q ⊓ T.maxGenEigenspace (a j)) (P ⊓ T.maxGenEigenspace (a j))
      (fun k ↦ F k ⊓ T.maxGenEigenspace (a j)) := by
  refine H.inf_maxGenEigenspace (hQ j) (fun i ↦ b i = j) ?_
    (fun _ h ↦ isUnit_sub_of_ne_block hu hn h)
  rintro i rfl
  exact hn i

/-- At each step the new vectors can be lifted from the indicated
primary component. -/
theorem le_sup_primary (i : Fin n) :
    F i.succ ≤ F i.castSucc ⊔ T.maxGenEigenspace (a (b i)) := by
  apply le_sup_maxGenEigenspace_of_scalar (H.monotone (Fin.castSucc_le_succ i)) (H.scalar i)
    (H.le_map_sup_maxGenEigenspace (hQ (b i)) _ i.castSucc) (hn i)
  intro k
  by_cases hk : b k = b i
  · rw [← hk]
    exact .inl (hn k)
  · exact .inr (isUnit_sub_of_ne_block hu hn hk)

/-- Recover every stage of a scalar flag from the intersections with
its primary components, together with the original bottom submodule. -/
theorem eq_sup_iSup_inf_maxGenEigenspace (k : Fin (n + 1)) :
    F k = Q ⊔ ⨆ j, F k ⊓ T.maxGenEigenspace (a j) := by
  refine le_antisymm ?_ (sup_le (H.mem_Icc k).1 (iSup_le fun _ ↦ inf_le_left))
  induction k using Fin.induction with
  | zero => rw [H.first]; exact le_sup_left
  | succ i ih =>
    have h := H.monotone (Fin.castSucc_le_succ i)
    have he := H.le_sup_primary hu hn hQ i
    have hh : F i.succ = F i.castSucc ⊔ (F i.succ ⊓ T.maxGenEigenspace (a (b i))) := by
      rw [inf_comm, ← sup_inf_assoc_of_le _ h, inf_eq_right.mpr he]
    refine hh.le.trans (sup_le (ih.trans (sup_le_sup le_rfl
      (iSup_mono fun j ↦ inf_le_inf_right _ h))) ?_)
    exact le_sup_of_le_right (le_iSup (fun j ↦ F i.succ ⊓ T.maxGenEigenspace (a j)) (b i))

end IsScalarFlag

end Submodule
