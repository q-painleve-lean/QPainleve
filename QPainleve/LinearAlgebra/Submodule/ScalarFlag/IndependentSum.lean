/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
import TauCeti.Order.SupIndep
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-! # Assembling ordered scalar flags in independent summands -/

public section

namespace Submodule.IsScalarFlag

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ}
    {A B : ι → Submodule R M} {G : ι → Fin (n + 1) → Submodule R M}

/-- A rank-zero step of a scalar flag is stationary. -/
theorem eq_of_rank_eq_zero {Q P : Submodule R M} {F : Fin (n + 1) → Submodule R M}
    (H : IsScalarFlag T c d Q P F) {i : Fin n} (hi : d i = 0) : F i.succ = F i.castSucc := by
  have := H.finite i
  have := H.projective i
  refine le_antisymm (Subquotient.subsingleton_iff.mp
    ((Module.rankAtStalk_eq_zero_iff_subsingleton (R := R)).mp ?_))
    (H.monotone (Fin.castSucc_le_succ i))
  exact funext fun p ↦ (H.rank i p).trans hi

variable [DecidableEq ι] {b : Fin n → ι}
    (H : ∀ j, IsScalarFlag T c (fun i ↦ if b i = j then d i else 0) (A j) (B j) (G j))

include H

/-- Only the summand specified by the label changes at each step. -/
theorem iSup_succ_eq (i : Fin n) :
    (⨆ j, G j i.succ) = (⨆ j, G j i.castSucc) ⊔ G (b i) i.succ := by
  refine le_antisymm (iSup_le fun j ↦ ?_) (sup_le (iSup_mono fun j ↦
    (H j).monotone (Fin.castSucc_le_succ i)) (le_iSup (fun j ↦ G j i.succ) (b i)))
  by_cases hj : b i = j
  · subst j
    exact le_sup_right
  · rw [(H j).eq_of_rank_eq_zero (i := i) (ite_eq_right hj)]
    exact le_sup_of_le_left (le_iSup (fun j ↦ G j i.castSucc) j)

/-- The global quotient of a sum of independent flags identifies with
the quotient of its active summand. -/
noncomputable def iSupGradeEquiv (hi : iSupIndep B) (i : Fin n) :
    (⨆ j, G j i.succ).Subquotient (⨆ j, G j i.castSucc) ≃ₗ[R]
      (G (b i) i.succ).Subquotient (G (b i) i.castSucc) := by
  have he (k : Fin (n + 1)) : (⨆ j, G j k) ⊓ B (b i) = G (b i) k :=
    hi.iSup_inf_eq_of_le (fun j ↦ ((H j).mem_Icc k).2) (b i)
  have hl : (⨆ j, G j i.succ) ≤ (⨆ j, G j i.castSucc) ⊔ B (b i) := by
    rw [iSup_succ_eq H i]
    exact sup_le_sup le_rfl ((H (b i)).mem_Icc i.succ).2
  exact (infSubquotientEquivOfLeSup
    (iSup_mono fun j ↦ (H j).monotone (Fin.castSucc_le_succ i)) hl).symm.trans
      (subquotientEquivOfEq _ _ _ _ (he i.castSucc) (he i.succ))

/-- The inverse equivalence sends a representative in the active
summand to its class in the whole step. -/
@[simp] theorem iSupGradeEquiv_symm_mk (hi : iSupIndep B) (i : Fin n)
    (x : G (b i) i.succ) :
    (iSupGradeEquiv H hi i).symm (Quotient.mk x) =
      Quotient.mk (inclusion (le_iSup (fun j ↦ G j i.succ) (b i)) x) := by
  simp only [iSupGradeEquiv, LinearEquiv.symm_trans_apply, subquotientEquivOfEq_symm_mk,
    LinearEquiv.symm_symm, infSubquotientEquivOfLeSup_apply_mk]
  rfl

/-- Sum independent flags with one specified summand contributing each
step. The scalar identities hold on the sum without independence. -/
theorem iSup (hi : iSupIndep B) :
    IsScalarFlag T c d (⨆ j, A j) (⨆ j, B j) (fun k ↦ ⨆ j, G j k) where
  first := by simp only [fun j ↦ (H j).first]
  last := by simp only [fun j ↦ (H j).last]
  monotone _ _ h := iSup_mono fun j ↦ (H j).monotone h
  finite i := by
    have := (H (b i)).finite i
    exact .equiv (iSupGradeEquiv H hi i).symm
  projective i := by
    have := (H (b i)).projective i
    exact .of_equiv' (iSupGradeEquiv H hi i).symm
  rank i p := by
    rw [Module.rankAtStalk_eq_of_equiv (iSupGradeEquiv H hi i), (H (b i)).rank, ite_eq_left rfl]
  scalar i := by
    suffices h : (⨆ j, G j i.succ) ≤ (⨆ j, G j i.castSucc).comap (T - c i • 1) from
      fun _ hx ↦ h hx
    exact iSup_le fun j x hx ↦ mem_iSup_of_mem j ((H j).scalar i x hx)

end Submodule.IsScalarFlag
