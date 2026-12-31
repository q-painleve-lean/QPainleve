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

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (h : finrank ℤ N = 2) {R : Type*} [CommSemiring R] (q : Rˣ)

local notation "A" => OrientedTorus o h q

open LaurentPolynomial
open scoped TensorProduct

variable {x y : Dual ℤ N} (hy : y (o.transverse h x) = 1)

local notation "X" => projectionX o h q x
local notation "D" => projectionRight o h q x

include hy in
private theorem exists_projection_complement :
    ∃ w : N, x w = 1 ∧ o.intersectionForm w = y := by
  let w := (o.intersectionFormEquiv h).symm y
  have he : o.intersectionForm w = y := o.intersectionForm_intersectionFormEquiv_symm h y
  exact ⟨w, by rw [← o.intersectionForm_transverse h x, he, hy], he⟩

include hy in
/-- Shearing the complement by a multiple of the projection character
multiplies the shift on the left by the corresponding power of `X`. -/
theorem of_add_smul_projection (k : ℤ) :
    (of (ofAdd (y + k • x)) : A) = (↑((X) ^ k) : A) * of (ofAdd y) := by
  obtain ⟨w, hw, he⟩ := exists_projection_complement o h hy
  have hyw : y w = 0 := by rw [← he, o.intersectionForm_self]
  let a := AlgHom.id R (A)
  have hx : (rayOperatorEquiv o h q hw a).X = X :=
    rayOperatorEquiv_X_eq_map_projectionX o h q hw a
  have hk : weight (k, 1) = 0 := by simp [weight_of_isCoprime isCoprime_one_right]
  have eq := apply_of_eq_ordered o h q hw a (y + k • x)
  simp only [LinearMap.add_apply, hyw, LinearMap.smul_apply, hw, smul_eq_mul, mul_one, zero_add,
    o.apply_transverse, mul_zero, add_zero, hx] at eq
  rw [hy, hk, zpow_zero, Units.val_one, one_smul, zpow_one, Units.val_mul,
    rayOperatorEquiv_F, he] at eq
  exact eq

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

/-- Every degree-one monomial identifies a module with its first translate. -/
theorem projectionShiftGenerator_tmul_bijective :
    Function.Bijective (fun b : H ↦ projectionShiftGenerator o h q hy ⊗ₜ[R[T;T⁻¹]] b) := by
  obtain ⟨w, hw, he⟩ := exists_projection_complement o h hy
  have hgen : projectionShiftGenerator o h q hy = projectionRightEquiv o h q hw 1 1 := by
    apply Subtype.ext
    rw [coe_projectionShiftGenerator, coe_projectionRightEquiv, map_one, mul_one, zpow_one,
      rayOperatorEquiv_F, he, AlgHom.id_apply]
  rw [hgen]
  simp_rw [← projectionShiftEquiv_symm_apply]
  exact (projectionShiftEquiv o h q H hw 1).symm.bijective

/-- Shearing acts by the corresponding Laurent monomial on the left. -/
theorem projectionShiftAction_T_tmul (k : ℤ) (b : H) :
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

end QPainleve.IntegralTorus
