/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.Algebra.QuantumTorus.Laurent.Basic
public import QPainleve.Algebra.QuantumTorus.Intertwiner
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower

/-!
# Laurent shifts and quantum torus operators

Fixing the Laurent module fixes the coordinate operator. The remaining
datum is precisely a bijective semilinear shift. On morphisms, the
intertwining equations recover Laurent linearity and horizontality.
-/

public noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial TauCeti LinearMap.GeneralLinearGroup

namespace QPainleve.IntegralTorus.Operators

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M] {q : Rˣ}

variable {f : M →ₛₗ[(rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])] M}

/-- The quantum torus acts on Laurent sections by the coordinate and
the semilinear shift. -/
def ofLaurentShift (hf : Function.Bijective f) : Operators q (Module.End R M) := by
  let e := f.restrictScalarsₛₗ (τ := RingHom.id R) (rescaleEquiv q).commutes
  have he : ⇑e = f := LinearMap.coe_restrictScalarsₛₗ _ _
  refine ⟨Units.map (Algebra.lsmul R R M (A := R[T;T⁻¹])) (genericUnit R),
    ofLinearEquiv (LinearEquiv.ofBijective e (he.symm ▸ hf)), ?_⟩
  apply Units.ext
  apply LinearMap.ext
  intro x
  change e ((genericUnit R : R[T;T⁻¹]) • x) =
    (q : R) • (genericUnit R : R[T;T⁻¹]) • e x
  rw [he, genericUnit_val, f.map_smulₛₗ]
  change rescaleEquiv q (T 1) • f x = _
  rw [rescaleEquiv_apply, rescale_T, zpow_one, mul_smul, laurentPolynomialC_smul]

variable (hf : Function.Bijective f)

@[simp] theorem ofLaurentShift_X :
    (ofLaurentShift hf).X.val = Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) := by
  change Algebra.lsmul R R M (genericUnit R : R[T;T⁻¹]) = _
  rw [genericUnit_val]

@[simp] theorem ofLaurentShift_F_apply (x : M) : (ofLaurentShift hf).F.val x = f x :=
  LinearMap.restrictScalarsₛₗ_apply (τ := RingHom.id R) (rescaleEquiv q).commutes f x

/-- Operators with fixed Laurent coordinate correspond to bijective
shifts, without any freeness assumption. -/
def laurentShiftEquiv (q : Rˣ) (M : Type*) [AddCommMonoid M] [Module R M]
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M] :
    {B : Operators q (Module.End R M) //
      Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) = B.X.val} ≃
    {g : M →ₛₗ[(rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])] M // Function.Bijective g} where
  toFun B := ⟨B.val.laurentShift B.property, B.val.laurentShift_bijective B.property⟩
  invFun g := ⟨ofLaurentShift g.property, (ofLaurentShift_X g.property).symm⟩
  left_inv B := by
    apply Subtype.ext
    apply Operators.ext
    · exact Units.ext ((ofLaurentShift_X (B.val.laurentShift_bijective B.property)).trans
        B.property)
    · apply Units.ext
      apply LinearMap.ext
      intro x
      exact (ofLaurentShift_F_apply (B.val.laurentShift_bijective B.property) x).trans
        (B.val.laurentShift_apply B.property x)
  right_inv g := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact ((ofLaurentShift g.property).laurentShift_apply
      (ofLaurentShift_X g.property).symm x).trans (ofLaurentShift_F_apply g.property x)

@[simp] theorem laurentShiftEquiv_apply
    (B : {B : Operators q (Module.End R M) //
      Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) = B.X.val}) :
    (laurentShiftEquiv q M B).val = B.val.laurentShift B.property := by rfl

@[simp] theorem laurentShiftEquiv_symm_apply
    (g : {g : M →ₛₗ[(rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])] M // Function.Bijective g}) :
    ((laurentShiftEquiv q M).symm g).val = ofLaurentShift g.property := by rfl

variable [AddCommMonoid N] [Module R N] [Module R[T;T⁻¹] N] [IsScalarTower R R[T;T⁻¹] N]
    {g : N →ₛₗ[(rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])] N} (hg : Function.Bijective g)

/-- An intertwiner is exactly a horizontal map linear over Laurent polynomials. -/
theorem mem_intertwiners_ofLaurentShift_iff (u : M →ₗ[R] N) :
    u ∈ (ofLaurentShift hf).intertwiners (ofLaurentShift hg) ↔
      (∀ a : R[T;T⁻¹], ∀ x, u (a • x) = a • u x) ∧ Function.Semiconj u f g := by
  rw [mem_intertwiners_iff, ofLaurentShift_X, ofLaurentShift_X, and_comm]
  simp only [Function.Semiconj, ofLaurentShift_F_apply]
  exact and_congr_left fun _ ↦
    ⟨fun h ↦ u.map_smul_of_map_T_one_smul (AlgHom.id _ _) h, fun h ↦ h (T 1)⟩

end QPainleve.IntegralTorus.Operators
