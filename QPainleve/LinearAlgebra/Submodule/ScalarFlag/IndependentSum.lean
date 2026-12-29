/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
public import QPainleve.LinearAlgebra.Quotient.Subquotient.IndependentSum

/-! # Assembling ordered scalar flags with overlapping summands -/

public section

namespace Submodule.IsScalarFlag

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ}
    {A B : ι → Submodule R M} {G : ι → Fin (n + 1) → Submodule R M}

variable [DecidableEq ι] {b : Fin n → ι}
    (H : ∀ j, IsScalarFlag T c (fun i ↦ if b i = j then d i else 0) (A j) (B j) (G j))

include H

private noncomputable def grade (i : Fin n)
    (hi : d i ≠ 0 →
      G (b i) i.succ ⊓ (⨆ j, G j i.castSucc) ≤ G (b i) i.castSucc) :
    (⨆ j, G j i.succ).Subquotient (⨆ j, G j i.castSucc) ≃ₗ[R]
      (G (b i) i.succ).Subquotient (G (b i) i.castSucc) := by
  by_cases hz : d i = 0
  · have h (j : ι) := (H j).eq_of_rank_eq_zero (i := i) (by simp [hz])
    have hsum : (⨆ j, G j i.succ) = ⨆ j, G j i.castSucc := iSup_congr h
    have total := Subquotient.subsingleton_iff.mpr hsum.le
    have active := Subquotient.subsingleton_iff.mpr (h (b i)).le
    exact LinearEquiv.ofSubsingleton _ _
  · exact QPainleve.iSupGradeEquiv (b i) ((H (b i)).monotone (Fin.castSucc_le_succ i))
      (fun j hj ↦ (H j).eq_of_rank_eq_zero (i := i) (ite_eq_right (Ne.symm hj)))
      (hi hz)

/-- Assemble the stages by taking sums. Only a step of positive rank
requires that the active stage meet the preceding sum in its own
preceding stage. -/
theorem iSup (hi : ∀ i : Fin n, d i ≠ 0 →
      G (b i) i.succ ⊓ (⨆ j, G j i.castSucc) ≤ G (b i) i.castSucc) :
    IsScalarFlag T c d (⨆ j, A j) (⨆ j, B j) (fun k ↦ ⨆ j, G j k) where
  first := by simp only [fun j ↦ (H j).first]
  last := by simp only [fun j ↦ (H j).last]
  monotone _ _ h := iSup_mono fun j ↦ (H j).monotone h
  finite i := by
    have := (H (b i)).finite i
    exact .equiv (grade H i (hi i)).symm
  projective i := by
    have := (H (b i)).projective i
    exact .of_equiv' (grade H i (hi i)).symm
  rank i p := by
    rw [Module.rankAtStalk_eq_of_equiv (grade H i (hi i)), (H (b i)).rank, ite_eq_left rfl]
  scalar i := by
    suffices h : (⨆ j, G j i.succ) ≤ (⨆ j, G j i.castSucc).comap (T - c i • 1) from
      fun _ hx ↦ h hx
    exact iSup_le fun j x hx ↦ mem_iSup_of_mem j ((H j).scalar i x hx)

end Submodule.IsScalarFlag
