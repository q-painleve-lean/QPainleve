/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.NoncompactPart

/-! # Blocks supported between distinct labels -/

public section

namespace Matrix

variable {ι L V : Type*} [DecidableEq L]

/-- Taking the noncompact part commutes with every zero-preserving map. -/
@[simp] theorem map_noncompactPart {W : Type*} [Zero V] [Zero W] (s : ι → L)
    (X : Matrix ι ι V) (f : V → W) (hf : f 0 = 0) :
    (noncompactPart s X).map f = noncompactPart s (X.map f) := by
  ext i j
  simp only [Matrix.map_apply, noncompactPart_apply, apply_ite f, hf]

/-- The noncompact part fixes exactly the matrices vanishing between equal labels. -/
theorem noncompactPart_eq_self_iff [Zero V] {s : ι → L} {X : Matrix ι ι V} :
    noncompactPart s X = X ↔ ∀ i j, s i = s j → X i j = 0 := by
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    simp [hij]
  · ext i j
    by_cases hij : s i = s j <;> simp [hij, h]

variable {r : ι → Type*} (s : ι → L)

local notation "I" => (Σ i, r i)
local notation "ιᵣ" => @Sigma.mk ι r

/-- The noncompact part acts on a whole block at once. -/
@[simp] theorem submatrix_noncompactPart [Zero V] (X : Matrix I I V) (i j : ι) :
    (noncompactPart (s ∘ Sigma.fst) X).submatrix (ιᵣ i) (ιᵣ j) =
      if s i = s j then 0 else X.submatrix (ιᵣ i) (ιᵣ j) := by
  by_cases h : s i = s j <;> ext <;> simp [h]

variable [DecidableEq ι] (D : ∀ i, Matrix (r i) (r i) V)

/-- A block diagonal matrix is supported on equal labels for any labelling of the blocks. -/
@[simp] theorem compactPart_blockDiagonal' [Zero V] :
    compactPart (s ∘ Sigma.fst) (blockDiagonal' D) = blockDiagonal' D := by
  apply compactPart_eq_self_iff.mpr
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  exact blockDiagonal'_apply_ne D x y (fun e ↦ h (congrArg s e))

variable [NonUnitalNonAssocSemiring V] [Fintype (Σ i, r i)]

/-- Right multiplication by a block model respects the noncompact part. -/
@[simp] theorem noncompactPart_mul_blockDiagonal' (X : Matrix I I V) :
    noncompactPart (s ∘ Sigma.fst) (X * blockDiagonal' D : Matrix I I V) =
      noncompactPart (s ∘ Sigma.fst) X * blockDiagonal' D :=
  noncompactPart_mul_of_compactPart_eq_right (compactPart_blockDiagonal' s D) X

/-- Left multiplication by a block model respects the noncompact part. -/
@[simp] theorem noncompactPart_blockDiagonal'_mul (X : Matrix I I V) :
    noncompactPart (s ∘ Sigma.fst) (blockDiagonal' D * X : Matrix I I V) =
      blockDiagonal' D * noncompactPart (s ∘ Sigma.fst) X :=
  noncompactPart_mul_of_compactPart_eq_left (compactPart_blockDiagonal' s D) X

end Matrix
