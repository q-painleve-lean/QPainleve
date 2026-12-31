/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic
import TauCeti.LinearAlgebra.Submodule.Quotient

/-! # Transport of subquotients with identical images in a common quotient -/

public noncomputable section

namespace Submodule.Subquotient

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {S H P : Submodule R M} (h : S.map P.mkQ = H.map P.mkQ)

/-- Canonical identification by the residue in the ambient quotient.
Neither numerator needs to contain the other. -/
def equivOfMapMkQEq (h : S.map P.mkQ = H.map P.mkQ) : S.Subquotient P ≃ₗ[R] H.Subquotient P :=
  S.quotientComapSubtypeEquivMapMkQ P ≪≫ₗ LinearEquiv.ofEq _ _ h ≪≫ₗ
    (H.quotientComapSubtypeEquivMapMkQ P).symm

@[simp] theorem toQuotient_equivOfMapMkQEq (x : S.Subquotient P) :
    toQuotient H P (equivOfMapMkQEq h x) = toQuotient S P x := by
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective _ x
  obtain ⟨y, hy⟩ := Quotient.mk_surjective _ (equivOfMapMkQEq h (Quotient.mk z))
  rw [← hy, toQuotient_mk, toQuotient_mk]
  rw [equivOfMapMkQEq, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    eq_comm, LinearEquiv.symm_apply_eq] at hy
  have he := congrArg Subtype.val hy
  rw [LinearEquiv.coe_ofEq_apply, coe_quotientComapSubtypeEquivMapMkQ_mk,
    coe_quotientComapSubtypeEquivMapMkQ_mk] at he
  exact he.symm

@[simp] theorem equivOfMapMkQEq_symm :
    (equivOfMapMkQEq h).symm = equivOfMapMkQEq h.symm := by
  apply LinearEquiv.ext
  intro x
  apply (equivOfMapMkQEq h).injective
  apply toQuotient_injective H P
  rw [LinearEquiv.apply_symm_apply, toQuotient_equivOfMapMkQEq,
    toQuotient_equivOfMapMkQEq]

/-- Two representatives correspond precisely when their ambient residues agree. -/
theorem equivOfMapMkQEq_mk_eq_mk_iff (x : S) (y : H) :
    equivOfMapMkQEq h (Quotient.mk x) = Quotient.mk y ↔ P.mkQ (x : M) = P.mkQ (y : M) := by
  rw [← (toQuotient_injective H P).eq_iff, toQuotient_equivOfMapMkQEq, toQuotient_mk,
    toQuotient_mk]
  rfl

end Submodule.Subquotient
