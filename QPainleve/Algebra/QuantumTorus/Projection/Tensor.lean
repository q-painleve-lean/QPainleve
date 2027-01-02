/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Polynomial.Laurent.Rescale.Basic
public import QPainleve.Algebra.QuantumTorus.Projection.Module

/-!
# Multiplication of homogeneous pieces over the Laurent algebra

The first tensor factor carries the right action, the second the left.
Consequently the scalar action on the tensor product corresponds to a
rescaled left action in the target. Multiplication itself uses no complement.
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

variable (x : Dual ℤ N)

local notation "L" => projectionLeft o h q x
local notation "D" => projectionRight o h q x
local notation "σ" i:arg => (rescaleEquiv (q ^ i) : R[T;T⁻¹] →+* R[T;T⁻¹])
local notation "inc" => laurentEval (R := R) (projectionX o h q x)

/-- Multiplication over the Laurent algebra, semilinear for the scalar
action at the common boundary. -/
def projectionTensorMul (i j : ℤ) :
    D i ⊗[R[T;T⁻¹]] L j →ₛₗ[σ i] L (i + j) := by
  refine TensorProduct.lift (LinearMap.mk₂'ₛₗ (σ i) (σ i)
    (fun a b ↦ ⟨(a : A) * b, (mem_projectionLeft o h q x _ _).mpr
      (SetLike.mul_mem_graded ((mem_projectionRight o h q x _ _).mp a.property)
        ((mem_projectionLeft o h q x _ _).mp b.property))⟩) ?_ ?_ ?_ ?_)
  · intro a a' b
    exact Subtype.ext (add_mul (a : A) a' b)
  · intro p a b
    apply Subtype.ext
    change (↑(p • a) : A) * b = (inc) (rescaleEquiv (q ^ i) p) * ((a : A) * b)
    rw [coe_smul_projectionRight, rescaleEquiv_apply, mul_laurentEval_of_mem_projectionGrade
      o h q ((mem_projectionRight o h q x _ _).mp a.property), mul_assoc]
  · intro a b b'
    exact Subtype.ext (mul_add (a : A) b b')
  · intro p a b
    apply Subtype.ext
    change (a : A) * (↑(p • b) : A) = (inc) (rescaleEquiv (q ^ i) p) * ((a : A) * b)
    rw [coe_smul_projectionLeft, ← mul_assoc, rescaleEquiv_apply,
      mul_laurentEval_of_mem_projectionGrade o h q
        ((mem_projectionRight o h q x _ _).mp a.property), mul_assoc]

local notation "μ" => projectionTensorMul o h q x

@[simp] theorem coe_projectionTensorMul_tmul {i j : ℤ} (a : D i) (b : L j) :
    (μ i j (a ⊗ₜ[R[T;T⁻¹]] b) : A) = (a : A) * b := by rfl

variable {x} {w : N} (hw : x w = 1)

local notation "eL" => projectionLeftEquiv o h q hw
local notation "eD" => projectionRightEquiv o h q hw

/-- In coordinates the middle scalars multiply before crossing the first shift. -/
@[simp] theorem projectionTensorMul_projectionRightEquiv_tmul_projectionLeftEquiv
    (i j : ℤ) (p r : R[T;T⁻¹]) :
    μ i j (eD i p ⊗ₜ[R[T;T⁻¹]] eL j r) =
      eL (i + j) (rescaleEquiv (q ^ i) (p * r)) := by
  apply Subtype.ext
  rw [coe_projectionTensorMul_tmul, coe_projectionLeftEquiv, coe_projectionRightEquiv,
    coe_projectionLeftEquiv, rescaleEquiv_apply, zpow_add, Units.val_mul,
    ← mul_assoc, mul_assoc _ ((inc) p), ← map_mul,
    mul_laurentEval_of_mem_projectionGrade o h q (zpow_F_mem_projectionGrade o h q hw i),
    mul_assoc]

variable (hx : IsPrimitive x)

include hx in
/-- Multiplication identifies the balanced product with the sum-degree
component. In coordinates it is conjugate to the tensor unitor. -/
theorem projectionTensorMul_bijective (i j : ℤ) : Function.Bijective (μ i j) := by
  obtain ⟨w, hw⟩ := Dual.isPrimitive_iff_exists_apply_eq_one.mp hx
  let e := TensorProduct.congr (projectionRightEquiv o h q hw i) (projectionLeftEquiv o h q hw j)
  let u := TensorProduct.lid R[T;T⁻¹] R[T;T⁻¹]
  have he : (μ i j).comp e.toLinearMap =
      (projectionLeftEquiv o h q hw (i + j)).toLinearMap.comp
        ((σ i).toSemilinearMap.comp u.toLinearMap) := by
    apply TensorProduct.ext'
    intro p r
    exact projectionTensorMul_projectionRightEquiv_tmul_projectionLeftEquiv o h q hw i j p r
  apply (Function.Bijective.of_comp_iff _ e.bijective).mp
  change Function.Bijective ((μ i j).comp e.toLinearMap)
  rw [he]
  exact (projectionLeftEquiv o h q hw (i + j)).bijective.comp
    ((rescaleEquiv (q ^ i)).bijective.comp u.bijective)

/-- Canonical multiplication equivalence for a primitive projection. -/
def projectionTensorMulEquiv (i j : ℤ) :
    D i ⊗[R[T;T⁻¹]] L j ≃ₛₗ[σ i] L (i + j) :=
  LinearEquiv.ofBijective (μ i j) (projectionTensorMul_bijective o h q hx i j)

@[simp] theorem projectionTensorMulEquiv_apply (i j : ℤ) (a : D i ⊗[R[T;T⁻¹]] L j) :
    projectionTensorMulEquiv o h q hx i j a = μ i j a := by rfl

/-- Split off the first shift, moving the coefficient to the middle. -/
@[simp] theorem projectionTensorMulEquiv_symm_projectionLeftEquiv (i j : ℤ) (p : R[T;T⁻¹]) :
    (projectionTensorMulEquiv o h q hx i j).symm (eL (i + j) p) =
      eD i 1 ⊗ₜ[R[T;T⁻¹]] eL j ((rescaleEquiv (q ^ i)).symm p) := by
  rw [LinearEquiv.symm_apply_eq, projectionTensorMulEquiv_apply,
    projectionTensorMul_projectionRightEquiv_tmul_projectionLeftEquiv, one_mul,
    AlgEquiv.apply_symm_apply]

/-- The inverse multiplication map on an arbitrary homogeneous element in left coordinates. -/
theorem projectionTensorMulEquiv_symm_apply (i j : ℤ) (a : L (i + j)) :
    (projectionTensorMulEquiv o h q hx i j).symm a =
      eD i 1 ⊗ₜ[R[T;T⁻¹]] eL j ((rescaleEquiv (q ^ i)).symm ((eL (i + j)).symm a)) := by
  obtain ⟨p, rfl⟩ := (eL (i + j)).surjective a
  rw [projectionTensorMulEquiv_symm_projectionLeftEquiv, LinearEquiv.symm_apply_apply]

end Orientation
