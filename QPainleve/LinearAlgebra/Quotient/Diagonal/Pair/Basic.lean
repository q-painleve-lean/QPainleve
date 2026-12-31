/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Prod.Basic
import QPainleve.LinearAlgebra.Pi.Projection

/-! # Diagonals with at most two nontrivial components -/

public noncomputable section

open LinearMap Function

namespace Submodule

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (P : ι → Submodule R M)
    {a b : ι} (hab : a ≠ b) (ht : ∀ i, i ≠ a → i ≠ b → P i = ⊤)

local notation "D" => (LinearMap.pi fun i ↦ mkQ (P i))

include ht in
/-- The kernel only sees the two remaining steps. -/
theorem ker_pi_mkQ_of_pair : ker D = P a ⊓ P b := by
  rw [ker_pi, iInf_congr fun i ↦ ker_mkQ (P i)]
  refine le_antisymm (le_inf (iInf_le _ a) (iInf_le _ b)) (le_iInf fun i ↦ ?_)
  by_cases ha : i = a
  · rw [ha]
    exact inf_le_left
  by_cases hb : i = b
  · rw [hb]
    exact inf_le_right
  rw [ht i ha hb]
  exact le_top

/-- The cokernel can be computed without deleting or renumbering the
trivial quotient coordinates. -/
def cokernelPiMkQEquivOfPair (hab : a ≠ b) (ht : ∀ i, i ≠ a → i ≠ b → P i = ⊤) :
    ((∀ i, M ⧸ P i) ⧸ LinearMap.range D) ≃ₗ[R] M ⧸ (P a ⊔ P b) :=
  Quotient.equiv _ _
    (LinearEquiv.piPairOfSubsingleton R (fun i ↦ M ⧸ P i) hab
      fun i hi hj ↦ Quotient.subsingleton_iff.mpr (ht i hi hj))
    (by
      rw [← range_comp]
      congr 1
      ext x <;> simp [LinearMap.comp_apply]) ≪≫ₗ
    cokernelProdMkQEquiv (P a) (P b)

@[simp] theorem cokernelPiMkQEquivOfPair_mk (x : ι → M) :
    cokernelPiMkQEquivOfPair P hab ht (Quotient.mk fun i ↦ Quotient.mk (x i)) =
      Quotient.mk (x b - x a) := by
  rw [cokernelPiMkQEquivOfPair, LinearEquiv.trans_apply, Quotient.equiv_apply]
  rw [mapQ_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.piPairOfSubsingleton_apply]
  exact cokernelProdMkQEquiv_mk (P a) (P b) (x a) (x b)

/-- Represent a common obstruction by putting its lift in the second coordinate. -/
@[simp] theorem cokernelPiMkQEquivOfPair_symm_mk [DecidableEq ι] (x : M) :
    (cokernelPiMkQEquivOfPair P hab ht).symm (Quotient.mk x) =
      Quotient.mk (fun i ↦ (P i).mkQ ((Pi.single b x : ι → M) i)) := by
  apply (cokernelPiMkQEquivOfPair P hab ht).symm_apply_eq.mpr
  simp [hab]

include hab ht in
/-- With two remaining steps, their sum determines surjectivity of the diagonal. -/
theorem surjective_pi_mkQ_iff_of_pair : Function.Surjective D ↔ P a ⊔ P b = ⊤ := by
  rw [← range_eq_top, ← Quotient.subsingleton_iff,
    (cokernelPiMkQEquivOfPair P hab ht).toEquiv.subsingleton_congr, Quotient.subsingleton_iff]

end Submodule
