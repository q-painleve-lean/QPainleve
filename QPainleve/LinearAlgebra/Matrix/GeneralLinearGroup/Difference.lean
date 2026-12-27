/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.DualNumber.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DualNumber

/-!
# Matrix difference equations over the dual numbers

An invertible matrix `A` and a coefficient endomorphism `σ` give the twisted
difference operator `b ↦ b − A⁻¹ σ(b) A`. This is the infinitesimal action of
the gauges `1 + εb` on lifts `A(1 − εf)` of `A`. These coordinates are taken on
the right so the inverse matrix is `(1 + εf) A⁻¹`.
-/

public noncomputable section

open TauCeti Matrix

namespace Matrix.GeneralLinearGroup

variable {K R S n : Type*} [CommSemiring K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Fintype n] [DecidableEq n]

/-- Entrywise coefficient change acts on both the reduction and the infinitesimal
part of a dual-number matrix. -/
@[simp]
theorem map_firstOrderMatrix (φ : R →ₐ[K] S) (A : GL n R) (F : Matrix n n R) :
    GeneralLinearGroup.map (φ.dualNumberMap : DualNumber R →+* DualNumber S)
        (firstOrderMatrix A F) =
      firstOrderMatrix (GeneralLinearGroup.map (φ : R →+* S) A) (φ.mapMatrix F) := by
  ext i j
  · simp [GeneralLinearGroup.map_apply]
  · simp only [GeneralLinearGroup.map_apply, coe_firstOrderMatrix,
      RingHom.coe_coe, AlgHom.dualNumberMap_snd, snd_dualNumberMatrix_apply,
      AlgHom.mapMatrix_apply, val_map_apply]
    exact congrFun₂ (map_mul φ.mapMatrix F (A : Matrix n n R)) i j

variable (A : GL n R) (σ : R →ₐ[K] R)

/-- The right logarithmic variation `A(1 − εF)`. -/
def rightLift (F : Matrix n n R) : GL n (DualNumber R) :=
  (firstOrderMatrix A⁻¹ F)⁻¹

@[simp]
theorem inv_rightLift (F : Matrix n n R) :
    (rightLift A F)⁻¹ = firstOrderMatrix A⁻¹ F :=
  inv_inv _

@[simp]
theorem glDualNumberReduction_rightLift (F : Matrix n n R) :
    glDualNumberReduction n R (rightLift A F) = A := by
  rw [rightLift, map_inv, glDualNumberReduction_firstOrderMatrix, inv_inv]

/-- Zero variation is scalar extension along the constant-dual-number inclusion. -/
@[simp] theorem rightLift_zero :
    rightLift A 0 = GeneralLinearGroup.map (TrivSqZeroExt.inlHom R R) A := by
  rw [rightLift, firstOrderMatrix_zero_right, map_inv, inv_inv]

/-- The lift has reduction `A` and infinitesimal coefficient `−AF`. -/
@[simp]
theorem coe_rightLift (F : Matrix n n R) :
    (rightLift A F : Matrix n n (DualNumber R)) =
      dualNumberMatrix A (-(A : Matrix n n R) * F) := by
  simp [rightLift, mul_assoc]

/-- Equality of invertible lifts detects the right logarithmic variation. -/
theorem rightLift_injective : Function.Injective (rightLift A) :=
  fun _ _ h ↦ firstOrderMatrix_injective A⁻¹ (_root_.inv_inj.mp h)

/-- Every invertible lift of `A` is represented uniquely by a right logarithmic variation. -/
theorem existsUnique_rightLift (L : GL n (DualNumber R)) (h : glDualNumberReduction n R L = A) :
    ∃! F, L = rightLift A F := by
  have he := eq_firstOrderMatrix L⁻¹
  rw [map_inv, h] at he
  refine ⟨_, inv_eq_iff_eq_inv.mp he, ?_⟩
  exact fun F hF ↦ rightLift_injective A (hF.symm.trans (inv_eq_iff_eq_inv.mp he))

/-- Scalar extension commutes with the right logarithmic coordinates. -/
@[simp]
theorem map_rightLift (φ : R →ₐ[K] S) (F : Matrix n n R) :
    GeneralLinearGroup.map (φ.dualNumberMap : DualNumber R →+* DualNumber S) (rightLift A F) =
      rightLift (GeneralLinearGroup.map (φ : R →+* S) A) (φ.mapMatrix F) := by
  rw [rightLift, rightLift, map_inv, map_firstOrderMatrix, map_inv]

section TwistedDifference

variable {K R S n : Type*} [CommSemiring K] [Ring R] [Ring S]
    [Algebra K R] [Algebra K S] [Fintype n] [DecidableEq n]
    (A : GL n R) (σ : R →ₐ[K] R)

/-- The differential of a twisted frame change in right-frame coordinates. -/
def twistedDifference : Module.End K (Matrix n n R) :=
  LinearMap.id - (LinearMap.mulLeftRight K (↑(A⁻¹), ↑A)).comp σ.mapMatrix.toLinearMap

theorem twistedDifference_apply (b : Matrix n n R) :
    twistedDifference A σ b = b - (↑(A⁻¹) : Matrix n n R) * σ.mapMatrix b * (A : Matrix n n R) :=
  by rfl

/-- Twisted differences restrict to the corresponding local twisted differences. -/
theorem map_twistedDifference (τ : S →ₐ[K] S) (r : R →ₐ[K] S)
    (hr : τ.comp r = r.comp σ) (b : Matrix n n R) :
    r.mapMatrix (twistedDifference A σ b) =
      twistedDifference (Units.map (r.mapMatrix (m := n)).toMonoidHom A) τ (r.mapMatrix b) := by
  have hi : r.mapMatrix (σ.mapMatrix b) = τ.mapMatrix (r.mapMatrix b) := by
    ext i j
    exact DFunLike.congr_fun hr.symm (b i j)
  rw [twistedDifference_apply, twistedDifference_apply, map_sub, map_mul, map_mul, hi]
  rfl

end TwistedDifference

/-- The two-sided twisted gauge equation on invertible lifts is exactly
translation by the twisted difference of the infinitesimal gauge. -/
theorem rightLift_gauge_iff (b F G : Matrix n n R) :
    GeneralLinearGroup.map (σ.dualNumberMap : DualNumber R →+* DualNumber R)
        (firstOrderMatrix 1 b) * rightLift A F =
      rightLift A G * firstOrderMatrix 1 b ↔ G - F = twistedDifference A σ b := by
  rw [map_firstOrderMatrix, map_one, rightLift, rightLift,
    eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul,
    firstOrderMatrix_mul, firstOrderMatrix_mul, mul_one, one_mul,
    (firstOrderMatrix_injective _).eq_iff, twistedDifference_apply]
  rw [inv_inv, inv_one, Units.val_one, one_mul, mul_one,
    ← eq_sub_iff_add_eq, add_sub_right_comm, ← sub_eq_iff_eq_add]

end Matrix.GeneralLinearGroup
