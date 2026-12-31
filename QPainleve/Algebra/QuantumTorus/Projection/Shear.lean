/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Projection.Shift

/-!
# Changing the degree-one shift

The shear by a multiple of the projection character is a Laurent monomial
on the left. Moving it through the balanced product introduces the factor
`q⁻ᵏ` on the right.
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

variable {x y : Dual ℤ N} (hy : y (o.transverse h x) = 1)

local notation "D" => projectionRight o h q x

/-- A degree-one character as a generator of the right Laurent module. -/
def projectionShiftGenerator (hy : y (o.transverse h x) = 1) : D 1 :=
  ⟨of (ofAdd y), (mem_projectionRight o h q x 1 _).mpr
    (by simpa only [hy] using of_mem_projectionGrade o h q x y)⟩

@[simp] theorem coe_projectionShiftGenerator :
    (projectionShiftGenerator o h q hy : A) = of (ofAdd y) := by rfl

/-- The change of generator in right Laurent coordinates. -/
theorem projectionShiftGenerator_add_smul (k : ℤ) :
    projectionShiftGenerator o h q (show (y + k • x) (o.transverse h x) = 1 by simp [hy]) =
      (C ((q ^ (-k) : Rˣ) : R) * T k) • projectionShiftGenerator o h q hy := by
  have hs : C ((q ^ (-k) : Rˣ) : R) * T k = (rescaleEquiv (q ^ (1 : ℤ))).symm (T k) := by
    rw [rescaleEquiv_symm_apply, zpow_one, rescale_T, inv_zpow, zpow_neg]
  apply Subtype.ext
  rw [coe_projectionShiftGenerator, of_add_smul_projection o h q hy, hs,
    coe_smul_projectionRight, mul_laurentEval_of_mem_projectionGrade o h q
      ((mem_projectionRight o h q x 1 _).mp (projectionShiftGenerator o h q hy).property),
    ← rescaleEquiv_apply, AlgEquiv.apply_symm_apply, coe_projectionShiftGenerator, laurentEval_T]

variable {H : Type*} [AddCommMonoid H] [Module R[T;T⁻¹] H]

variable {w : N} (hw : x w = 1)

local notation "eD" => projectionRightEquiv o h q hw
local notation "E" => projectionShiftEquiv o h q H hw
local notation "F" => projectionShiftTransport o h q H hw
local notation "g" => projectionShiftGenerator o h q hy

/-- The character dual to the complement is the unit vector in right coordinates. -/
theorem projectionShiftGenerator_eq_projectionRightEquiv (he : o.intersectionForm w = y) :
    g = eD 1 1 := by
  apply Subtype.ext
  rw [coe_projectionShiftGenerator, coe_projectionRightEquiv, map_one, mul_one, zpow_one,
    rayOperatorEquiv_F, he, AlgHom.id_apply]

@[simp] theorem projectionRightEquiv_symm_projectionShiftGenerator
    (he : o.intersectionForm w = y) :
    (eD 1).symm g = 1 := by
  rw [projectionShiftGenerator_eq_projectionRightEquiv o h q hy hw he,
    LinearEquiv.symm_apply_apply]

/-- The chosen generator acts as the identity in the coordinates of the first translate. -/
theorem projectionShiftEquiv_projectionShiftGenerator_tmul (he : o.intersectionForm w = y) (b : H) :
    E 1 (g ⊗ₜ[R[T;T⁻¹]] b) = b := by
  rw [projectionShiftEquiv_tmul, projectionRightEquiv_symm_projectionShiftGenerator o h q hy hw he,
    one_smul]

/-- The forward step from the unit vector in degree zero uses the chosen generator. -/
theorem projectionShiftTransport_zero_one_projectionRightEquiv_tmul
    (he : o.intersectionForm w = y) (b : H) :
    F 0 1 (eD 0 1 ⊗ₜ[R[T;T⁻¹]] b) = g ⊗ₜ[R[T;T⁻¹]] b := by
  rw [projectionShiftTransport_projectionRightEquiv_tmul,
    projectionShiftGenerator_eq_projectionRightEquiv o h q hy hw he]

/-- Inserting the generator is the inverse of the coordinate map in degree one. -/
theorem projectionShiftGenerator_tmul_eq_projectionShiftEquiv_symm
    (he : o.intersectionForm w = y) (b : H) :
    g ⊗ₜ[R[T;T⁻¹]] b = (E 1).symm b :=
  (LinearEquiv.eq_symm_apply _).mpr
    (projectionShiftEquiv_projectionShiftGenerator_tmul o h q hy hw he b)

/-- Every degree-one monomial identifies a module with its first translate. -/
theorem projectionShiftGenerator_tmul_bijective :
    Function.Bijective (fun b : H ↦ g ⊗ₜ[R[T;T⁻¹]] b) := by
  obtain ⟨w, hw, he⟩ := o.exists_apply_eq_one_and_intersectionForm_eq h hy
  simp_rw [projectionShiftGenerator_tmul_eq_projectionShiftEquiv_symm o h q hy hw he]
  exact (projectionShiftEquiv o h q H hw 1).symm.bijective

/-- Shearing acts by the corresponding Laurent monomial on the left. -/
theorem projectionShiftAction_T_projectionShiftGenerator_tmul (k : ℤ) (b : H) :
    projectionShiftAction o h q x H 1 (T k)
        (projectionShiftGenerator o h q hy ⊗ₜ[R[T;T⁻¹]] b) =
      projectionShiftGenerator o h q (show (y + k • x) (o.transverse h x) = 1 by simp [hy])
        ⊗ₜ[R[T;T⁻¹]] b := by
  apply projectionShiftAction_tmul
  rw [coe_projectionShiftGenerator, coe_projectionShiftGenerator, laurentEval_T,
    of_add_smul_projection o h q hy]

/-- Changing the shift in a translate of any Laurent module. -/
theorem projectionShiftGenerator_add_smul_tmul (k : ℤ) (b : H) :
    projectionShiftGenerator o h q (show (y + k • x) (o.transverse h x) = 1 by simp [hy])
        ⊗ₜ[R[T;T⁻¹]] b =
      projectionShiftGenerator o h q hy ⊗ₜ[R[T;T⁻¹]] ((C ((q ^ (-k) : Rˣ) : R) * T k) • b) := by
  rw [projectionShiftGenerator_add_smul o h q hy, TensorProduct.smul_tmul]

/-- Coordinates of the sheared generator on the first translate. -/
theorem projectionShiftEquiv_projectionShiftGenerator_add_smul_tmul
    (he : o.intersectionForm w = y) (k : ℤ) (b : H) :
    E 1 (projectionShiftGenerator o h q
      (show (y + k • x) (o.transverse h x) = 1 by simp [hy]) ⊗ₜ[R[T;T⁻¹]] b) =
      (C ((q ^ (-k) : Rˣ) : R) * T k) • b := by
  rw [projectionShiftGenerator_add_smul_tmul o h q hy,
    projectionShiftEquiv_projectionShiftGenerator_tmul o h q hy hw he]

/-- Changing the complement changes the forward step by a monomial on the original module. -/
theorem projectionShiftTransport_zero_one_of_intersectionForm_eq_add_smul
    {w' : N} (hw' : x w' = 1) (k : ℤ) (he : o.intersectionForm w' = o.intersectionForm w + k • x)
    (b : H) :
    projectionShiftTransport o h q H hw' 0 1 (eD 0 1 ⊗ₜ[R[T;T⁻¹]] b) =
      F 0 1 (eD 0 1 ⊗ₜ[R[T;T⁻¹]] ((C ((q ^ (-k) : Rˣ) : R) * T k) • b)) := by
  have h₀ := projectionRightEquiv_zero_eq o h q hw hw'
  have h₁ : o.intersectionForm w (o.transverse h x) = 1 := by simp [hw]
  have h₂ : (o.intersectionForm w + k • x) (o.transverse h x) = 1 := by simp [hw]
  rw [h₀, projectionShiftTransport_zero_one_projectionRightEquiv_tmul o h q h₂ hw' he,
    ← h₀, projectionShiftTransport_zero_one_projectionRightEquiv_tmul o h q h₁ hw rfl,
    projectionShiftGenerator_add_smul_tmul o h q h₁]

end Orientation
