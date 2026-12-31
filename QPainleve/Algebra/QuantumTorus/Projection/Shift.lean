/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Projection.Tensor

/-!
# Translating Laurent modules along the projection grading

In the balanced product of a homogeneous piece with a Laurent module the
standard scalar action is the one at the middle. The residual left action
is obtained by inverse rescaling. This construction needs neither a basis
of the Laurent module nor finiteness of that module.
-/

public noncomputable section

open Module Multiplicative TauCeti TwistedMonoidAlgebra

open QPainleve.IntegralTorus

namespace Orientation

variable {N : Type*} [AddCommGroup N] [Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (h : finrank ℤ N = 2) {R : Type*} [CommSemiring R] (q : Rˣ)

local notation "A" => OrientedTorus o h q

open LaurentPolynomial
open scoped TensorProduct

variable (x : Dual ℤ N) (H : Type*) [AddCommMonoid H] [Module R[T;T⁻¹] H]

local notation "D" => projectionRight o h q x
local notation "L" => projectionLeft o h q x
local notation "inc" => laurentEval (R := R) (projectionX o h q x)
local notation "S" n:arg => D n ⊗[R[T;T⁻¹]] H

/-- The residual action of Laurent polynomials on the left of the tensor product. -/
def projectionShiftAction (n : ℤ) : R[T;T⁻¹] →+* End R[T;T⁻¹] (S n) :=
  (algebraMap _ _).comp (rescaleEquiv (q ^ n)).symm.toRingEquiv.toRingHom

variable {H}

local notation "act" => projectionShiftAction o h q x

theorem projectionShiftAction_apply (n : ℤ) (p : R[T;T⁻¹]) (a : S n) :
    act H n p a = (rescaleEquiv (q ^ n)).symm p • a := by rfl

@[simp] theorem projectionShiftAction_zero (p : R[T;T⁻¹]) (a : S 0) :
    act H 0 p a = p • a := by
  rw [projectionShiftAction_apply, rescaleEquiv_symm_apply, zpow_zero, inv_one, rescale_one]
  rfl

/-- A Laurent-linear map on the second factor intertwines the residual actions. -/
theorem projectionShiftAction_lTensor {K : Type*} [AddCommMonoid K] [Module R[T;T⁻¹] K]
    (f : H →ₗ[R[T;T⁻¹]] K) (n : ℤ) (p : R[T;T⁻¹]) (a : S n) :
    f.lTensor (D n) (act H n p a) = act K n p (f.lTensor (D n) a) := by
  rw [projectionShiftAction_apply, projectionShiftAction_apply, map_smul]

/-- The monomial of exponent `k` acts in degree `n` with the factor `q ^ (-(n * k))`. -/
theorem projectionShiftAction_T_apply (n k : ℤ) (a : S n) :
    act H n (T k) a = (C ((q ^ (-(n * k)) : Rˣ) : R) * T k) • a := by
  rw [projectionShiftAction_apply, rescaleEquiv_symm_apply, rescale_T, inv_zpow,
    ← zpow_mul, zpow_neg]

/-- On a pure tensor the residual action multiplies the first factor on the left. -/
theorem projectionShiftAction_tmul {n : ℤ} (p : R[T;T⁻¹]) {a a' : D n}
    (ha' : (a' : A) = (inc) p * a) (b : H) :
    act H n p (a ⊗ₜ[R[T;T⁻¹]] b) = a' ⊗ₜ[R[T;T⁻¹]] b := by
  rw [projectionShiftAction_apply, TensorProduct.smul_tmul']
  congr 1
  apply Subtype.ext
  rw [coe_smul_projectionRight, mul_laurentEval_of_mem_projectionGrade o h q
    ((mem_projectionRight o h q x _ _).mp a.property), ← rescaleEquiv_apply,
    AlgEquiv.apply_symm_apply, ha']

/-- Multiplication intertwines the residual action with the usual left action. -/
theorem projectionTensorMul_projectionShiftAction (i j : ℤ) (p : R[T;T⁻¹])
    (a : D i ⊗[R[T;T⁻¹]] L j) :
    projectionTensorMul o h q x i j (act (L j) i p a) =
      p • projectionTensorMul o h q x i j a := by
  rw [projectionShiftAction_apply, map_smulₛₗ]
  change rescaleEquiv (q ^ i) ((rescaleEquiv (q ^ i)).symm p) • _ = _
  rw [AlgEquiv.apply_symm_apply]

variable {x} {w : N} (hw : x w = 1) (H)

local notation "eD" => projectionRightEquiv o h q hw

/-- A choice of shift identifies a translate with the original module
for the middle action. -/
def projectionShiftEquiv (n : ℤ) : (S n) ≃ₗ[R[T;T⁻¹]] H :=
  ((eD n).symm.rTensor H).trans (TensorProduct.lid _ _)

variable {H}

local notation "E" => projectionShiftEquiv o h q

@[simp] theorem projectionShiftEquiv_tmul {n : ℤ} (a : D n) (b : H) :
    E H hw n (a ⊗ₜ[R[T;T⁻¹]] b) = (eD n).symm a • b := by
  rw [projectionShiftEquiv, LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul,
    TensorProduct.lid_tmul]

@[simp] theorem projectionShiftEquiv_symm_apply (n : ℤ) (b : H) :
    (E H hw n).symm b = eD n 1 ⊗ₜ[R[T;T⁻¹]] b := by
  rw [LinearEquiv.symm_apply_eq, projectionShiftEquiv_tmul,
    LinearEquiv.symm_apply_apply, one_smul]

/-- Under the chosen identification the residual left action is inverse rescaling. -/
theorem projectionShiftEquiv_projectionShiftAction (n : ℤ) (p : R[T;T⁻¹]) (a : S n) :
    E H hw n (act H n p a) = (rescaleEquiv (q ^ n)).symm p • E H hw n a := by
  exact (E H hw n).map_smul ((rescaleEquiv (q ^ n)).symm p) a

/-- The identification commutes with all Laurent-linear maps. -/
theorem projectionShiftEquiv_lTensor {K : Type*} [AddCommMonoid K] [Module R[T;T⁻¹] K]
    (f : H →ₗ[R[T;T⁻¹]] K) (n : ℤ) (a : S n) :
    E K hw n (f.lTensor (D n) a) = f (E H hw n a) := by
  obtain ⟨b, rfl⟩ := (E H hw n).symm.surjective a
  rw [LinearEquiv.apply_symm_apply, projectionShiftEquiv_symm_apply,
    LinearMap.lTensor_tmul, projectionShiftEquiv_tmul, LinearEquiv.symm_apply_apply, one_smul]

variable (H)

/-- Transport from one translate to another by powers of a fixed shift.
The step from `i` to `i + 1` is the forward shift on the summands. -/
def projectionShiftTransport (i j : ℤ) : (S i) ≃ₗ[R[T;T⁻¹]] (S j) :=
  (E H hw i).trans (E H hw j).symm

variable {H}

local notation "F" => projectionShiftTransport o h q

theorem projectionShiftTransport_def (i j : ℤ) :
    F H hw i j = (E H hw i).trans (E H hw j).symm := by rfl

@[simp] theorem projectionShiftTransport_symm (i j : ℤ) :
    (F H hw i j).symm = F H hw j i := by rfl

@[simp] theorem projectionShiftEquiv_projectionShiftTransport (i j : ℤ) (a : S i) :
    E H hw j (F H hw i j a) = E H hw i a :=
  (E H hw j).apply_symm_apply _

@[simp↓] theorem projectionShiftTransport_projectionShiftEquiv_symm (i j : ℤ) (b : H) :
    F H hw i j ((E H hw i).symm b) = (E H hw j).symm b :=
  congrArg (E H hw j).symm ((E H hw i).apply_symm_apply b)

/-- Transport a pure tensor by moving its right Laurent coordinate to the second factor. -/
theorem projectionShiftTransport_tmul (i j : ℤ) (a : D i) (b : H) :
    F H hw i j (a ⊗ₜ[R[T;T⁻¹]] b) =
      eD j 1 ⊗ₜ[R[T;T⁻¹]] ((eD i).symm a • b) := by
  rw [projectionShiftTransport_def, LinearEquiv.trans_apply, projectionShiftEquiv_tmul,
    projectionShiftEquiv_symm_apply]

@[simp] theorem projectionShiftTransport_projectionRightEquiv_tmul (i j : ℤ)
    (p : R[T;T⁻¹]) (b : H) :
    F H hw i j (eD i p ⊗ₜ[R[T;T⁻¹]] b) = eD j p ⊗ₜ[R[T;T⁻¹]] b := by
  apply (E H hw j).injective
  simp only [projectionShiftEquiv_projectionShiftTransport, projectionShiftEquiv_tmul,
    LinearEquiv.symm_apply_apply]

@[simp] theorem projectionShiftTransport_self (i : ℤ) :
    F H hw i i = LinearEquiv.refl _ _ :=
  LinearEquiv.self_trans_symm _

@[simp] theorem projectionShiftTransport_trans (i j k : ℤ) :
    (F H hw i j).trans (F H hw j k) = F H hw i k := by
  ext a
  apply (E H hw k).injective
  simp only [LinearEquiv.trans_apply, projectionShiftEquiv_projectionShiftTransport]

@[simp] theorem projectionShiftTransport_projectionShiftTransport (i j k : ℤ) (a : S i) :
    F H hw j k (F H hw i j a) = F H hw i k a := by
  rw [← LinearEquiv.trans_apply, projectionShiftTransport_trans]

/-- From degree `i` to degree `j`, the Laurent variable is rescaled by
`q ^ (j - i)` for the residual actions. -/
theorem projectionShiftTransport_projectionShiftAction (i j : ℤ) (p : R[T;T⁻¹]) (a : S i) :
    F H hw i j (act H i p a) =
      act H j (rescale R (q ^ (j - i)) p) (F H hw i j a) := by
  rw [projectionShiftAction_apply, projectionShiftAction_apply,
    LinearEquiv.map_smul, rescaleEquiv_symm_apply, rescaleEquiv_symm_apply,
    rescale_rescale, zpow_sub, inv_mul_cancel_left]

/-- Laurent-linear maps induce maps commuting with transport between translates. -/
theorem projectionShiftTransport_lTensor {K : Type*} [AddCommMonoid K] [Module R[T;T⁻¹] K]
    (f : H →ₗ[R[T;T⁻¹]] K) (i j : ℤ) (a : S i) :
    F K hw i j (f.lTensor (D i) a) = f.lTensor (D j) (F H hw i j a) := by
  apply (E K hw j).injective
  rw [projectionShiftEquiv_projectionShiftTransport, projectionShiftEquiv_lTensor,
    projectionShiftEquiv_lTensor, projectionShiftEquiv_projectionShiftTransport]

end Orientation
