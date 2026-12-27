/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Matrix.GeneralLinearGroup.DoubleOrbit.Tangent
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Tangent quotient of an elementary diagonal modification

Suppose an injective coefficient map inverts a parameter `t`. Changing the
left frame and ignoring regular right-frame variations gives the quotient
of the double-orbit tangent by the regular directions. When the diagonal
consists of `t` and `1`, restriction to the off-diagonal rectangle followed by
reduction modulo `t` identifies this quotient with a full rectangular matrix
space. This computes the actual quotient, including over nonreduced bases.
-/

public noncomputable section

namespace Matrix.GeneralLinearGroup

variable {K R S n : Type*} [CommRing K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    [Fintype n] [DecidableEq n] (f : R →ₐ[K] S) (A : GL n S)

/-- The regular infinitesimal directions inside the double-orbit tangent. -/
def regularInDoubleOrbit : Submodule K (doubleOrbitTangent f A) :=
  (regularDirections f n).comap (doubleOrbitTangent f A).subtype

/-- Contribution of the left frame to the tangent modulo the right frame. -/
def leftFrameClass :
    Matrix n n R →ₗ[K] (doubleOrbitTangent f A) ⧸ regularInDoubleOrbit f A :=
  (regularInDoubleOrbit f A).mkQ.comp
    (((LinearMap.mulLeftRight K (↑(A⁻¹), ↑A)).comp f.mapMatrix.toLinearMap).codRestrict
      (doubleOrbitTangent f A) (fun U ↦ (mem_doubleOrbitTangent_iff f A _).mpr
        ⟨U, 0, by rw [map_zero, zero_add]; rfl⟩))

/-- The left frame accounts for every tangent class modulo regular directions. -/
theorem leftFrameClass_surjective : Function.Surjective (leftFrameClass f A) := by
  intro y
  obtain ⟨⟨F, hF⟩, rfl⟩ := (regularInDoubleOrbit f A).mkQ_surjective y
  obtain ⟨U, V, rfl⟩ := (mem_doubleOrbitTangent_iff f A F).mp hF
  refine ⟨U, (Submodule.Quotient.eq _).mpr ?_⟩
  apply Submodule.mem_comap.mpr
  rw [mem_regularDirections_iff]
  refine ⟨-V, ?_⟩
  change f.mapMatrix (-V) =
    (↑(A⁻¹) : Matrix n n S) * f.mapMatrix U * (A : Matrix n n S) - (f.mapMatrix V + _)
  rw [map_neg, sub_add_eq_sub_sub_swap, sub_self, zero_sub]

/-- A left-frame change disappears exactly when its conjugate is regular. -/
theorem leftFrameClass_eq_zero_iff (U : Matrix n n R) :
    leftFrameClass f A U = 0 ↔
      ∃ V : Matrix n n R, f.mapMatrix U * (A : Matrix n n S) = A * f.mapMatrix V := by
  unfold leftFrameClass regularInDoubleOrbit
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap]
  rw [mem_regularDirections_iff]
  change (∃ V, f.mapMatrix V = (↑(A⁻¹) : Matrix n n S) * f.mapMatrix U * (A : Matrix n n S)) ↔ _
  exact exists_congr fun V ↦ by rw [mul_assoc, eq_comm, Units.inv_mul_eq_iff_eq_mul]

variable (s : Set n) (d : n → Sˣ) {z : Sˣ} {t : R}

/-- The rows with a single relative elementary divisor and the complementary
unit rows form a rectangular block of independent classes. -/
theorem leftFrameClass_diagonal_eq_zero_iff (hf : Function.Injective f)
    (h₁ : ∀ i ∈ s, (d i : S) = z * f t) (h₀ : ∀ i ∉ s, d i = z) (U : Matrix n n R) :
    leftFrameClass f (GeneralLinearGroup.diagonal d) U = 0 ↔
      ∀ i ∈ s, ∀ j ∉ s, t ∣ U i j := by
  classical
  rw [leftFrameClass_eq_zero_iff, coe_diagonal_apply]
  constructor
  · rintro ⟨V, hV⟩ i hi j hj
    refine ⟨V i j, hf ?_⟩
    apply z.isUnit.mul_right_inj.mp
    simpa [mul_diagonal, diagonal_mul, h₁ i hi, h₀ j hj, mul_comm, mul_assoc, mul_left_comm]
      using congrFun₂ hV i j
  · intro h
    choose g hg using h
    refine ⟨Matrix.of fun i j ↦
      if hi : i ∈ s then (if hj : j ∈ s then U i j else g i hi j hj)
      else if j ∈ s then U i j * t else U i j, ?_⟩
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · simp [hi, hj, h₁ i hi, h₁ j hj, mul_comm]
    · simp [hi, hj, h₁ i hi, h₀ j hj, hg i hi j hj, mul_comm, mul_left_comm]
    · simp [hi, hj, h₀ i hi, h₁ j hj, mul_comm, mul_left_comm]
    · simp [hi, hj, h₀ i hi, h₀ j hj, mul_comm]

variable {B : Type*} [AddCommGroup B] [Module K B] (e : R →ₗ[K] B)

private def residueBlock : Matrix n n R →ₗ[K] Matrix s ↥(sᶜ) B :=
  e.mapMatrix.comp (Matrix.submatrixLinearMap K Subtype.val Subtype.val)

omit [Fintype n] [DecidableEq n] in
private theorem residueBlock_surjective (he : Function.Surjective e) :
    Function.Surjective (residueBlock s e) := by
  classical
  intro Y
  choose v hv using he
  refine ⟨Matrix.of fun i j ↦
    if hi : i ∈ s then (if hj : j ∈ s then 0 else v (Y ⟨i, hi⟩ ⟨j, hj⟩)) else 0, ?_⟩
  ext i j
  simp [residueBlock, i.property, show (j : n) ∉ s from j.property, hv]

private theorem leftFrameClass_ker_diagonal (hf : Function.Injective f)
    (h₁ : ∀ i ∈ s, (d i : S) = z * f t) (h₀ : ∀ i ∉ s, d i = z)
    (hker : ∀ a, e a = 0 ↔ t ∣ a) :
    (leftFrameClass f (GeneralLinearGroup.diagonal d)).ker =
      (residueBlock s e).ker := by
  ext U
  rw [LinearMap.mem_ker, leftFrameClass_diagonal_eq_zero_iff f s d hf h₁ h₀,
    LinearMap.mem_ker, ← Matrix.ext_iff]
  simp only [residueBlock, LinearMap.comp_apply, Matrix.submatrixLinearMap_apply,
    LinearMap.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, Matrix.zero_apply,
    hker, Subtype.forall, Set.mem_compl_iff]

/-- For an elementary modification, reduction modulo the parameter gives
the entire quotient of the tangent space by the regular directions. -/
def elementaryTangentQuotientEquiv (hf : Function.Injective f)
    (h₁ : ∀ i ∈ s, (d i : S) = z * f t) (h₀ : ∀ i ∉ s, d i = z)
    (he : Function.Surjective e) (hker : ∀ a, e a = 0 ↔ t ∣ a) :
    ((doubleOrbitTangent f (GeneralLinearGroup.diagonal d)) ⧸
      regularInDoubleOrbit f (GeneralLinearGroup.diagonal d)) ≃ₗ[K] Matrix s ↥(sᶜ) B :=
  ((leftFrameClass f _).quotKerEquivOfSurjective (leftFrameClass_surjective f _)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (leftFrameClass_ker_diagonal f s d e hf h₁ h₀ hker)).trans
      ((residueBlock s e).quotKerEquivOfSurjective (residueBlock_surjective s e he)))

/-- The polar class is read from the left-frame variation in rows of the
modified block and columns of the complementary block. -/
@[simp]
theorem elementaryTangentQuotientEquiv_leftFrameClass (hf : Function.Injective f)
    (h₁ : ∀ i ∈ s, (d i : S) = z * f t) (h₀ : ∀ i ∉ s, d i = z)
    (he : Function.Surjective e) (hker : ∀ a, e a = 0 ↔ t ∣ a)
    (U : Matrix n n R) (i : s) (j : ↥(sᶜ)) :
    elementaryTangentQuotientEquiv f s d e hf h₁ h₀ he hker
      (leftFrameClass f (GeneralLinearGroup.diagonal d) U) i j =
      e (U i j) := by
  rw [elementaryTangentQuotientEquiv, LinearEquiv.trans_apply,
    LinearMap.quotKerEquivOfSurjective_symm_apply, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  simp [residueBlock]

end Matrix.GeneralLinearGroup
