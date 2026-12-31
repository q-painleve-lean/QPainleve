/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.End.TwistedCommute.Equiv
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Transport

/-! # Equivalence of scalar flags under a twisted intertwiner -/

public noncomputable section

namespace Submodule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {n : ℕ} {T : Module.End R M} {U : Module.End R N} (e : M ≃ₗ[R] N)
    {q : Rˣ} (he : ∀ x, e (T x) = (q : R) • U (e x)) (c : Fin n → R) (d : Fin n → ℕ)
    {Q P : Submodule R M} {Q' P' : Submodule R N}
    (hQ : Q.map e.toLinearMap = Q') (hP : P.map e.toLinearMap = P')

/-- For an intertwiner satisfying `e T = q U e`, the flags with eigenvalues
`q cᵢ` on the source correspond to flags with eigenvalues `cᵢ` on the target.
The actual intermediate submodules are transported in both directions. -/
def scalarFlagMapEquiv :
    {A // IsScalarFlag T (fun i ↦ (q : R) * c i) d Q P A} ≃
      {B // IsScalarFlag U c d Q' P' B} where
  toFun A := ⟨fun i ↦ (A.val i).map e.toLinearMap, by
    have hu (x) : U (e x) = (↑q⁻¹ : R) • e (T x) := by
      rw [he, smul_smul, Units.inv_mul, one_smul]
    simpa only [← mul_assoc, Units.inv_mul, one_mul, hQ, hP] using A.property.map e hu⟩
  invFun B := ⟨fun i ↦ (B.val i).map e.symm.toLinearMap, by
    have ht := (e.apply_eq_smul_iff_symm T U (q : R)).mp he
    simpa only [(map_symm_eq_iff e).mpr hQ, (map_symm_eq_iff e).mpr hP] using
      B.property.map e.symm ht⟩
  left_inv A := by
    apply Subtype.ext
    funext j
    exact (map_symm_eq_iff e).mpr rfl
  right_inv B := by
    apply Subtype.ext
    funext j
    exact (map_symm_eq_iff e.symm).mpr rfl

@[simp] theorem scalarFlagMapEquiv_apply
    (A : {A // IsScalarFlag T (fun i ↦ (q : R) * c i) d Q P A}) (j) :
    (scalarFlagMapEquiv e he c d hQ hP A).val j = (A.val j).map e.toLinearMap := by rfl

@[simp] theorem scalarFlagMapEquiv_symm_apply (B : {B // IsScalarFlag U c d Q' P' B}) (j) :
    ((scalarFlagMapEquiv e he c d hQ hP).symm B).val j = (B.val j).map e.symm.toLinearMap := by rfl

end Submodule
