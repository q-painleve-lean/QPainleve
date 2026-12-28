/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Prod
import TauCeti.LinearAlgebra.Isomorphisms

/-! # The obstruction to prescribing two residues -/

public noncomputable section

open LinearMap

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (P Q : Submodule R M)

/-- The cokernel of the two projections is the quotient by the sum of
the two denominators. Read the second residue minus the first. -/
def cokernelProdMkQEquiv :
    (((M ⧸ P) × (M ⧸ Q)) ⧸ LinearMap.range (P.mkQ.prod Q.mkQ)) ≃ₗ[R] M ⧸ (P ⊔ Q) :=
  (P.mkQ.quotientRangeProdEquiv Q.mkQ P.mkQ_surjective).symm ≪≫ₗ
    quotEquivOfEq _ (P.map Q.mkQ) (by rw [range_comp, range_subtype, ker_mkQ]) ≪≫ₗ
    quotientQuotientEquivQuotientSup Q P ≪≫ₗ quotEquivOfEq _ _ (sup_comm Q P)

@[simp] theorem cokernelProdMkQEquiv_mk (x y : M) :
    cokernelProdMkQEquiv P Q (Quotient.mk (Quotient.mk x, Quotient.mk y)) =
      Quotient.mk (y - x) := by
  let D := P.mkQ.prod Q.mkQ
  have he : (LinearMap.range D).mkQ (P.mkQ x, Q.mkQ y) =
      (LinearMap.range D).mkQ (0, Q.mkQ (y - x)) := by
    rw [show (0, Q.mkQ (y - x)) = (P.mkQ x, Q.mkQ y) - D x by simp [D], map_sub,
      mkQ_apply D.range (D x), (Quotient.mk_eq_zero _).mpr (mem_range_self D x), sub_zero]
  simp only [mkQ_apply D.range] at he
  change cokernelProdMkQEquiv P Q (Quotient.mk (P.mkQ x, Q.mkQ y)) = _
  rw [he, cokernelProdMkQEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply,
    ← quotientRangeProdEquiv_apply_mk P.mkQ Q.mkQ P.mkQ_surjective, LinearEquiv.symm_apply_apply,
    quotEquivOfEq_mk, mkQ_apply,
    quotientQuotientEquivQuotientSup_mk_mk, quotEquivOfEq_mk]

end Submodule
