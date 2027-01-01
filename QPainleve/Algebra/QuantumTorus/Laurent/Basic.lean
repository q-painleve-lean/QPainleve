/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.OperatorAction
public import QPainleve.Algebra.QuantumTorus.Semilinear
public import TauCeti.Algebra.Polynomial.Laurent.Basic

/-! # Semilinear shifts with a fixed Laurent coordinate -/

public noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial TauCeti

namespace QPainleve.IntegralTorus.Operators

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {q : Rˣ}
    (p : Operators q (Module.End R M))

variable [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]
    (hx : Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) = p.X.val)

/-- The shift of a torus representation is semilinear for the Laurent action
whose variable acts as the coordinate operator. -/
def laurentShift : M →ₛₗ[(rescaleEquiv q).toRingEquiv.toRingHom] M where
  toFun := p.F.val
  map_add' := map_add p.F.val
  map_smul' a x := by
    change p.F.val (a • x) = rescaleEquiv q a • p.F.val x
    rw [rescaleEquiv_apply]
    apply LinearMap.map_smul_of_map_T_one_smul
    intro y
    have hX (z : M) : (T 1 : R[T;T⁻¹]) • z = p.X.val z := DFunLike.congr_fun hx z
    rw [rescale_T, zpow_one, mul_smul, laurentPolynomialC_smul, hX, hX]
    exact DFunLike.congr_fun (congrArg Units.val p.relation) y

@[simp]
theorem laurentShift_apply (x : M) : p.laurentShift hx x = p.F.val x := by rfl

theorem laurentShift_bijective : Function.Bijective (p.laurentShift hx) := by
  exact MulAction.bijective p.F

section

variable {f : M →ₛₗ[(rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])] M}

/-- The quantum torus acts on Laurent sections by the coordinate and
the semilinear shift. -/
def ofLaurentShift (hf : Function.Bijective f) : Operators q (Module.End R M) := by
  refine ofSemilinear (T 1 : R[T;T⁻¹]) ?_ (rescaleEquiv q).commutes f hf ?_
  · change rescaleEquiv q (T 1) = _
    rw [rescaleEquiv_apply, rescale_T, zpow_one]
    rfl
  · rw [← genericUnit_val]
    exact MulAction.bijective (genericUnit R)

variable (hf : Function.Bijective f)

@[simp] theorem ofLaurentShift_X :
    (ofLaurentShift hf).X.val = Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) := by
  apply LinearMap.ext
  intro x
  erw [ofLaurentShift, ofSemilinear_X_apply]
  rfl

@[simp] theorem ofLaurentShift_F_apply (x : M) : (ofLaurentShift hf).F.val x = f x := by
  erw [ofLaurentShift, ofSemilinear_F_apply]

@[simp] theorem ofLaurentShift_laurentShift :
    ofLaurentShift (p.laurentShift_bijective hx) = p := by
  apply Operators.ext
  · exact Units.ext ((ofLaurentShift_X (p.laurentShift_bijective hx)).trans hx)
  · apply Units.ext
    apply LinearMap.ext
    intro x
    exact (ofLaurentShift_F_apply (p.laurentShift_bijective hx) x).trans (p.laurentShift_apply hx x)

@[simp] theorem laurentShift_ofLaurentShift :
    (ofLaurentShift hf).laurentShift (ofLaurentShift_X hf).symm = f := by
  apply LinearMap.ext
  intro x
  exact ((ofLaurentShift hf).laurentShift_apply (ofLaurentShift_X hf).symm x).trans
    (ofLaurentShift_F_apply hf x)

/-- Operators with fixed Laurent coordinate correspond to bijective
shifts, without any freeness assumption. -/
def laurentShiftEquiv (q : Rˣ) (M : Type*) [AddCommMonoid M] [Module R M]
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M] :
    {B : Operators q (Module.End R M) //
      Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) = B.X.val} ≃
    {g : M →ₛₗ[(rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])] M // Function.Bijective g} where
  toFun B := ⟨B.val.laurentShift B.property, B.val.laurentShift_bijective B.property⟩
  invFun g := ⟨ofLaurentShift g.property, (ofLaurentShift_X g.property).symm⟩
  left_inv B := Subtype.ext (B.val.ofLaurentShift_laurentShift B.property)
  right_inv g := Subtype.ext (laurentShift_ofLaurentShift g.property)

@[simp] theorem laurentShiftEquiv_apply
    (B : {B : Operators q (Module.End R M) //
      Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) = B.X.val}) :
    (laurentShiftEquiv q M B).val = B.val.laurentShift B.property := by rfl

@[simp] theorem laurentShiftEquiv_symm_apply
    (g : {g : M →ₛₗ[(rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])] M // Function.Bijective g}) :
    ((laurentShiftEquiv q M).symm g).val = ofLaurentShift g.property := by rfl

end

end QPainleve.IntegralTorus.Operators
