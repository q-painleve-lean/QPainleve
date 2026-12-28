/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Spectral.Sections
public import QPainleve.ToricQConnection.Quadratic.Degree
import QPainleve.LinearAlgebra.Matrix.LeftMul

/-!
# Multiplication on the quadratic spectral chart

The corrected sections vanish at the distinguished root even if its base
coordinate is that of the spectral point. Where both base differences are
units, multiplication by the universal root in this basis is the polynomial
matrix from the quadratic construction.
-/

public noncomputable section

open Polynomial AdjoinRoot Module Matrix
open QPainleve.ToricQConnection.Spectral

namespace QPainleve.ToricQConnection.Quadratic.Data

variable {R S : Type*} [CommRing R] [CommRing S] (P : Data R)

local notation "F" => Matrix.charpoly P.matrix

/-- The spectral point lies on the characteristic curve. -/
theorem point_charpoly : ((F).eval (C (P.w : R))).eval P.ξ = 0 := by
  simpa using P.point

/-- The marked root corresponds to the zero fibre coordinate. -/
theorem mark_charpoly : (F).eval₂ (evalRingHom P.mark) 0 = 0 := by
  simp [P.root]

/-- The base divided difference is the quadratic quotient. -/
theorem baseQuotient_charpoly : baseQuotient F P.ξ P.w = P.quotient := by
  simp [baseQuotient_eq, quotient_def]

/-- The polar is linear in the universal root. -/
theorem polar_charpoly : polar F P.w = X + C (C (P.w : R)) + C P.a := by
  apply (monic_X_sub_C (C (P.w : R))).isRegular.left
  dsimp only
  rw [mul_polar, P.charpoly_matrix]
  simp
  ring

/-- The quadratic correction solves both pole equations at the mark. -/
theorem isPoleValue_correction :
    IsPoleValue F P.ξ P.w (evalRingHom P.mark) 0 P.correction := by
  constructor
  · rw [P.polar_charpoly]
    simpa using P.sub_mul_correction
  · rw [P.baseQuotient_charpoly]
    simp

/-- Vanishing of the two sections characterizes the correction uniquely. -/
theorem vanish_iff_eq_correction (γ : R) :
    (∀ i : Fin 2, ∀ t, lift (evalRingHom P.mark) 0 P.mark_charpoly
      (pointSection P.matrix.charpoly_monic P.point_charpoly P.mark 0 γ i t) = 0) ↔
      γ = P.correction := by
  rw [pointSection_vanish_iff]
  have hu : IsUnit (0 - evalRingHom P.mark (C (P.w : R))) := by simp
  rw [poleValue_iff_fiber P.point_charpoly P.mark_charpoly hu.isRegular.left,
    ← P.isPoleValue_correction.fiber,
    hu.mul_right_inj]

variable (φ : R[X] →+* S)
    (hξ : IsUnit (φ (X - C P.ξ))) (hl : IsUnit (φ (X - C P.mark)))

/-- The quadratic point basis after extension of the base. -/
def basis : Basis (Fin 2) S (AdjoinRoot ((F).map φ)) :=
  open scoped Classical in
  if hS : Nontrivial S then
    pointBasis P.matrix.charpoly_monic (n := 0)
      (by
        let : Nontrivial R[X] := φ.domain_nontrivial
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
      φ hξ hl P.w 0 P.correction
  else
    letI := not_nontrivial_iff_subsingleton.mp hS
    default

/-- The first basis vector is the marked linear factor. -/
@[simp] theorem basis_zero :
    P.basis φ hξ hl 0 = of ((F).map φ) (φ (X - C P.mark)) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · let := Module.subsingleton S (AdjoinRoot ((F).map φ))
    exact Subsingleton.elim _ _
  rw [basis, dite_eq_left hS]
  exact pointBasis_zero ..

/-- The second basis vector is the rescaled linear polar minus the correction. -/
@[simp] theorem basis_one :
    P.basis φ hξ hl 1 = of ((F).map φ) (↑hξ.unit⁻¹) *
      AdjoinRoot.mk ((F).map φ) ((X + C (C (P.w : R)) + C P.a).map φ) -
      of ((F).map φ) (φ (C P.correction)) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · let := Module.subsingleton S (AdjoinRoot ((F).map φ))
    exact Subsingleton.elim _ _
  rw [basis, dite_eq_left hS]
  rw [← P.polar_charpoly]
  exact pointBasis_last ..

/-- Multiplication by the universal root has exactly the prescribed matrix. -/
theorem leftMulMatrix_basis :
    Algebra.leftMulMatrix (P.basis φ hξ hl) (AdjoinRoot.root ((F).map φ)) =
      φ.mapMatrix P.matrix := by
  let ψ := (of ((F).map φ)).comp φ
  let z := AdjoinRoot.root ((F).map φ)
  let g := of ((F).map φ) (↑hξ.unit⁻¹) *
    AdjoinRoot.mk ((F).map φ) ((polar F P.w).map φ)
  have hg : IsPoleValue F P.ξ P.w ψ z g := poleValue_root φ hξ _ P.point_charpoly
  have he : ⇑(P.basis φ hξ hl) = ![ψ (X - C P.mark), g - ψ (C P.correction)] := by
    funext i
    fin_cases i
    · exact P.basis_zero φ hξ hl
    · change P.basis φ hξ hl 1 = g - ψ (C P.correction)
      rw [P.basis_one, ← P.polar_charpoly]
      rfl
  rw [Algebra.leftMulMatrix_eq_iff_vecMul, he, AdjoinRoot.algebraMap_eq]
  apply P.vecMul_matrix ψ z g
  · rw [hg.base, P.polar_charpoly, eval₂_add, eval₂_add, eval₂_X, eval₂_C, eval₂_C]
  · rw [hg.fiber, P.baseQuotient_charpoly]

end QPainleve.ToricQConnection.Quadratic.Data
