/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Matrix.Block
import QPainleve.Data.Matrix.Block.Basic
import TauCeti.Data.Matrix.Block

/-! # Blocks supported between distinct labels -/

public section

namespace Matrix

variable {ι L : Type*} {r : ι → Type*} {t : ι → Type*} {u : ι → Type*} [DecidableEq L] (s : ι → L)

local notation "I" => (Σ i, r i)
local notation "J" => (Σ i, t i)
local notation "K" => (Σ i, u i)
local notation "ιₜ" => @Sigma.mk ι t
local notation "ιᵣ" => @Sigma.mk ι r

section Projection

variable {V : Type*} [AddZeroClass V]

/-- Keep exactly the rectangular blocks between different labels. -/
def offLabel : Matrix I J V →+ Matrix I J V where
  toFun X := Matrix.of fun i j ↦
    if s i.1 = s j.1 then 0 else X i j
  map_zero' := by ext i j; simp
  map_add' X Y := by
    ext i j
    by_cases h : s i.1 = s j.1 <;> simp [h]

@[simp]
theorem offLabel_apply (X : Matrix I J V) (i : I) (j : J) :
    offLabel s X i j =
      if s i.1 = s j.1 then 0 else X i j := by rfl

/-- The projection acts on a whole rectangular block at once. -/
@[simp] theorem submatrix_offLabel (X : Matrix I J V) (i j : ι) :
    (offLabel s X).submatrix (ιᵣ i) (ιₜ j) =
      if s i = s j then 0 else X.submatrix (ιᵣ i) (ιₜ j) := by
  by_cases h : s i = s j <;> ext <;> simp [h]

/-- The kernel consists of matrices supported on equal-label blocks. -/
theorem offLabel_eq_zero_iff (X : Matrix I J V) :
    offLabel s X = 0 ↔ ∀ i j, s i ≠ s j →
      X.submatrix (ιᵣ i) (ιₜ j) = 0 := by
  rw [eq_iff_submatrix_eq]
  simp only [submatrix_offLabel, submatrix_zero, Pi.zero_apply, ite_eq_left_iff, ne_eq]

/-- The projection fixes precisely the matrices vanishing between equal labels. -/
theorem offLabel_eq_self_iff (X : Matrix I J V) :
    offLabel s X = X ↔ ∀ i j, s i = s j →
      X.submatrix (ιᵣ i) (ιₜ j) = 0 := by
  rw [eq_iff_submatrix_eq]
  simp only [submatrix_offLabel, ite_eq_right_iff, eq_comm (a := (0 : Matrix _ _ V))]

@[simp] theorem offLabel_offLabel (X : Matrix I J V) :
    offLabel s (offLabel s X) = offLabel s X := by
  rw [offLabel_eq_self_iff]
  intro i j h
  rw [submatrix_offLabel, ite_eq_left h]

end Projection

/-- Deleting the equal-label blocks commutes with every zero-preserving map. -/
@[simp] theorem map_offLabel {V W : Type*} [AddZeroClass V] [AddZeroClass W]
    (X : Matrix I J V) (f : V → W) (hf : f 0 = 0) :
    (offLabel s X).map f = offLabel s (X.map f) := by
  ext i j
  simp only [Matrix.map_apply, offLabel_apply, apply_ite f, hf]

@[simp] theorem offLabel_one {V : Type*} [AddZeroClass V] [One V] [DecidableEq I] :
    offLabel s (1 : Matrix I I V) = 0 := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- Right multiplication by a block model respects the projection. -/
@[simp] theorem offLabel_mul_blockDiagonal' {V : Type*} [NonUnitalNonAssocSemiring V]
    [∀ i, Fintype (r i)] [Fintype ι] [DecidableEq ι]
    (X : Matrix K I V) (D : ∀ i, Matrix (r i) (t i) V) :
    offLabel s (X * blockDiagonal' D) = offLabel s X * blockDiagonal' D := by
  rw [eq_iff_submatrix_eq]
  intro i j
  rw [submatrix_offLabel, submatrix_mul_blockDiagonal', submatrix_mul_blockDiagonal',
    submatrix_offLabel]
  split <;> simp

/-- Left multiplication by a rectangular block model respects the projection. -/
@[simp] theorem offLabel_blockDiagonal'_mul {V : Type*} [NonUnitalNonAssocSemiring V]
    [∀ i, Fintype (r i)] [Fintype ι] [DecidableEq ι]
    (D : ∀ i, Matrix (t i) (r i) V) (X : Matrix I K V) :
    offLabel s (blockDiagonal' D * X) = blockDiagonal' D * offLabel s X := by
  rw [eq_iff_submatrix_eq]
  intro i j
  rw [submatrix_offLabel, submatrix_blockDiagonal'_mul, submatrix_blockDiagonal'_mul,
    submatrix_offLabel]
  split <;> simp

/-- A multiplier supported within each label leaves the model supported
within each label, even when a label comprises several blocks. -/
theorem offLabel_one_add_mul_blockDiagonal' {V : Type*} [NonUnitalNonAssocSemiring V] [One V]
    [DecidableEq I]
    [∀ i, Fintype (r i)] [Fintype ι] [DecidableEq ι]
    {X : Matrix I I V} (hx : offLabel s X = 0)
    (D : ∀ i, Matrix (r i) (t i) V) :
    offLabel s ((1 + X) * blockDiagonal' D) = 0 := by
  rw [offLabel_mul_blockDiagonal', map_add, hx, offLabel_one, add_zero, Matrix.zero_mul]

/-- Equal-label support is closed under multiplication, even when several blocks
share a label. -/
theorem offLabel_mul_eq_zero {V : Type*} [NonUnitalNonAssocSemiring V] [Fintype I]
    {X : Matrix J I V} {Y : Matrix I K V} (hx : offLabel s X = 0) (hy : offLabel s Y = 0) :
    offLabel s (X * Y) = 0 := by
  ext i j
  rw [offLabel_apply, Matrix.zero_apply]
  split
  · rfl
  next h =>
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases he : s i.1 = s k.1
    · have hkj : s k.1 ≠ s j.1 := he ▸ h
      have hy' := congrArg (fun M ↦ M k j) hy
      simp only [offLabel_apply, ite_eq_right hkj, Matrix.zero_apply] at hy'
      rw [hy', mul_zero]
    · have hx' := congrArg (fun M ↦ M i k) hx
      simp only [offLabel_apply, ite_eq_right he, Matrix.zero_apply] at hx'
      rw [hx', zero_mul]

end Matrix
