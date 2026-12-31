/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic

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
  simp only [toQuotient_eq_coe_quotientComapSubtypeEquivMapMkQ, equivOfMapMkQEq,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.coe_ofEq_apply]

/-- Transport from a subquotient to itself is the identity. -/
@[simp] theorem equivOfMapMkQEq_refl :
    equivOfMapMkQEq (S := S) (H := S) (P := P) rfl = LinearEquiv.refl R _ := by
  apply LinearEquiv.ext
  intro x
  apply toQuotient_injective S P
  rw [toQuotient_equivOfMapMkQEq, LinearEquiv.refl_apply]

@[simp] theorem equivOfMapMkQEq_symm :
    (equivOfMapMkQEq h).symm = equivOfMapMkQEq h.symm := by
  apply LinearEquiv.ext
  intro x
  rfl

/-- Two representatives correspond precisely when their ambient residues agree. -/
theorem equivOfMapMkQEq_mk_eq_mk_iff (x : S) (y : H) :
    equivOfMapMkQEq h (Quotient.mk x) = Quotient.mk y ↔ P.mkQ (x : M) = P.mkQ (y : M) := by
  rw [← (toQuotient_injective H P).eq_iff, toQuotient_equivOfMapMkQEq, toQuotient_mk,
    toQuotient_mk]
  rfl

end Submodule.Subquotient
