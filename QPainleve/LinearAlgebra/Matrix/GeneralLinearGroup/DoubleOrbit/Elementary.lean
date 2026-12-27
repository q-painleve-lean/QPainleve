/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Matrix.GeneralLinearGroup.DoubleOrbit.Tangent
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Tangent quotient of an elementary diagonal modification

Suppose a coefficient map inverts a parameter `t` and its kernel lies in `(t)`. Changing
the left frame and ignoring regular right-frame variations gives the quotient
of the double-orbit tangent by the regular directions. When the diagonal
consists of `t` and `1`, restriction to the off-diagonal rectangle followed by
reduction modulo `t` identifies this quotient with a full rectangular matrix
space. This computes the actual quotient, including over nonreduced bases.
-/

public noncomputable section

namespace Matrix.GeneralLinearGroup

variable {K R S n : Type*} [CommRing K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    [Fintype n] [DecidableEq n] (f : R →ₐ[K] S)

variable (s : Set n) (d : n → Sˣ) {z : Sˣ} {t : R}

/-- The rows with a single relative elementary divisor and the complementary
unit rows form a rectangular block of independent classes. -/
theorem leftFrameClass_diagonal_eq_zero_iff (hf : ∀ x, f x = 0 → t ∣ x)
    (h₁ : ∀ i ∈ s, (d i : S) = z * f t) (h₀ : ∀ i ∉ s, d i = z) (U : Matrix n n R) :
    leftFrameClass f (GeneralLinearGroup.diagonal d) U = 0 ↔
      ∀ i ∈ s, ∀ j ∉ s, t ∣ U i j := by
  classical
  let a := fun i ↦ if i ∈ s then t else 1
  have hd : (GeneralLinearGroup.diagonal d : Matrix n n S) =
      z.val • f.mapMatrix (Matrix.diagonal a) := by
    rw [coe_diagonal_apply, AlgHom.mapMatrix_apply, diagonal_map (map_zero f), ← diagonal_smul]
    congr 1
    funext i
    by_cases hi : i ∈ s
    · simp [a, hi, h₁ i hi]
    · simp [a, hi, h₀ i hi]
  rw [leftFrameClass_eq_zero_iff, hd]
  simp only [Matrix.mul_smul, Matrix.smul_mul, z.isUnit.smul_left_cancel, ← _root_.map_mul]
  have hdiv : (∃ V, f.mapMatrix (U * Matrix.diagonal a) =
      f.mapMatrix (Matrix.diagonal a * V)) ↔ ∀ i j, a i ∣ U i j * a j := by
    constructor
    · rintro ⟨V, hV⟩ i j
      have he := congrFun₂ hV i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, mul_diagonal, diagonal_mul] at he
      have hi : a i ∣ t := by simp [a]; split <;> simp
      apply (dvd_iff_dvd_of_dvd_sub (hi.trans (hf (U i j * a j - a i * V i j)
        (by rw [map_sub, he, sub_self])))).mpr
      exact dvd_mul_right _ _
    intro h
    obtain ⟨V, hv⟩ := exists_diagonal_mul_eq_mul_diagonal_iff.mpr h
    exact ⟨V, congrArg f.mapMatrix hv.symm⟩
  rw [hdiv]
  constructor
  · intro h i hi j hj
    simpa [a, hi, hj] using h i j
  intro h i j
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp [a, hi, hj]
    · simpa [a, hi, hj] using h i hi j hj
  simp [a, hi]

variable {B : Type*} [AddCommGroup B] [Module K B] (e : R →ₗ[K] B)

private def residueBlock : Matrix n n R →ₗ[K] Matrix s ↥(sᶜ) B :=
  e.mapMatrix.comp (Matrix.submatrixLinearMap K Subtype.val Subtype.val)

omit [Fintype n] [DecidableEq n] in
private theorem residueBlock_surjective (he : Function.Surjective e) :
    Function.Surjective (residueBlock s e) := by
  have hs : Function.Surjective (fun M : Matrix n n R ↦
      M.submatrix (Subtype.val : s → n) (Subtype.val : ↥(sᶜ) → n)) :=
    (Function.Injective.surjective_comp_right (Subtype.val_injective (p := (· ∈ s)))).comp
      (Function.Surjective.piMap fun _ ↦
        Function.Injective.surjective_comp_right (Subtype.val_injective (p := (· ∈ sᶜ))))
  intro Y
  obtain ⟨U, hU⟩ := (Matrix.map_surjective he).comp hs Y
  refine ⟨U, ?_⟩
  simpa only [residueBlock, LinearMap.comp_apply, LinearMap.mapMatrix_apply,
    Matrix.submatrixLinearMap_apply, Function.comp_apply] using hU

private theorem leftFrameClass_ker_diagonal (hf : ∀ x, f x = 0 → t ∣ x)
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
def elementaryTangentQuotientEquiv (hf : ∀ x, f x = 0 → t ∣ x)
    (h₁ : ∀ i ∈ s, (d i : S) = z * f t) (h₀ : ∀ i ∉ s, d i = z)
    (he : Function.Surjective e) (hker : ∀ a, e a = 0 ↔ t ∣ a) :
    ((doubleOrbitTangent f (GeneralLinearGroup.diagonal d)) ⧸
      regularInDoubleOrbit f (GeneralLinearGroup.diagonal d)) ≃ₗ[K] Matrix s ↥(sᶜ) B :=
  LinearMap.equivOfSurjectiveOfKerEq _ _ (leftFrameClass_surjective f _)
    (residueBlock_surjective s e he) (leftFrameClass_ker_diagonal f s d e hf h₁ h₀ hker)

/-- The polar class is read from the left-frame variation in rows of the
modified block and columns of the complementary block. -/
@[simp]
theorem elementaryTangentQuotientEquiv_leftFrameClass (hf : ∀ x, f x = 0 → t ∣ x)
    (h₁ : ∀ i ∈ s, (d i : S) = z * f t) (h₀ : ∀ i ∉ s, d i = z)
    (he : Function.Surjective e) (hker : ∀ a, e a = 0 ↔ t ∣ a)
    (U : Matrix n n R) (i : s) (j : ↥(sᶜ)) :
    elementaryTangentQuotientEquiv f s d e hf h₁ h₀ he hker
      (leftFrameClass f (GeneralLinearGroup.diagonal d) U) i j =
      e (U i j) := by
  rw [elementaryTangentQuotientEquiv, LinearMap.equivOfSurjectiveOfKerEq_apply]
  simp [residueBlock]

end Matrix.GeneralLinearGroup
