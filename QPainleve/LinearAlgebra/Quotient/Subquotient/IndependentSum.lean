/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
import QPainleve.Order.CompleteLattice
import QPainleve.Order.SupIndep
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-! # Subquotients of sums with a single active summand -/

public section

namespace Submodule

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {A B : ι → Submodule R M} (j : ι) (h : A j ≤ B j)
    (he : ∀ i, i ≠ j → B i = A i)
    (hd : Disjoint (B j) (⨆ i, ⨆ _ : i ≠ j, B i))

/-- If just one summand grows, the quotient of the two sums is the
corresponding quotient in that summand. Inactive summands may overlap. -/
noncomputable def iSupGradeEquiv :
    (⨆ i, B i).Subquotient (⨆ i, A i) ≃ₗ[R] (B j).Subquotient (A j) := by
  have hm (i) : A i ≤ B i := by
    by_cases hij : i = j
    · exact hij ▸ h
    · exact (he i hij).ge
  exact (infSubquotientEquivOfLeSup (iSup_mono hm) (iSup_eq_sup_of_eq_off j h he).le).symm.trans
    (subquotientEquivOfEq _ _ _ _ (hd.iSup_inf_eq_of_le hm)
      (hd.iSup_inf_eq_of_le (A := B) fun _ ↦ le_rfl))

/-- The inverse sends a representative in the active summand to its
class in the whole quotient. -/
@[simp] theorem iSupGradeEquiv_symm_mk (x : B j) :
    (iSupGradeEquiv j h he hd).symm (Quotient.mk x) =
      Quotient.mk (inclusion (le_iSup B j) x) := by
  simp only [iSupGradeEquiv, LinearEquiv.symm_trans_apply, subquotientEquivOfEq_symm_mk,
    LinearEquiv.symm_symm, infSubquotientEquivOfLeSup_apply_mk]
  rfl

/-- A representative from the active summand maps to its class in
the quotient of that summand. -/
@[simp] theorem iSupGradeEquiv_mk (x : B j) :
    iSupGradeEquiv j h he hd (Quotient.mk (inclusion (le_iSup B j) x)) =
      Quotient.mk x := by
  rw [← iSupGradeEquiv_symm_mk j h he hd, LinearEquiv.apply_symm_apply]

end Submodule
