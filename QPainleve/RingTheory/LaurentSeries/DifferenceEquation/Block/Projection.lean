/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Data.Matrix.BlockBijection
import TauCeti.Data.Matrix.Block

/-! # Blocks supported between distinct labels -/

public section

open Matrix

namespace TauCeti.LaurentSeries

variable {ι L : Type*} {r : ι → Type*} [DecidableEq L] (s : ι → L)

local notation "I" => (Σ i, r i)
local notation "ιᵣ" => @Sigma.mk ι r

section Projection

variable {V : Type*} [AddZeroClass V]

/-- Keep exactly the rectangular blocks between different slopes. -/
def offSlope : Matrix I I V →+ Matrix I I V where
  toFun X := Matrix.of fun i j ↦
    if s i.1 = s j.1 then 0 else X i j
  map_zero' := by ext i j; simp
  map_add' X Y := by
    ext i j
    by_cases h : s i.1 = s j.1 <;> simp [h]

@[simp]
theorem offSlope_apply (X : Matrix I I V) (i j : I) :
    offSlope s X i j =
      if s i.1 = s j.1 then 0 else X i j := by rfl

/-- The projection acts on a whole rectangular block at once. -/
@[simp] theorem submatrix_offSlope (X : Matrix I I V) (i j : ι) :
    (offSlope s X).submatrix (ιᵣ i) (ιᵣ j) =
      if s i = s j then 0 else X.submatrix (ιᵣ i) (ιᵣ j) := by
  by_cases h : s i = s j <;> ext <;> simp [h]

/-- The kernel consists of matrices supported on equal-slope blocks. -/
theorem offSlope_eq_zero_iff (X : Matrix I I V) :
    offSlope s X = 0 ↔ ∀ i j, s i ≠ s j →
      X.submatrix (ιᵣ i) (ιᵣ j) = 0 := by
  rw [eq_iff_submatrix_eq]
  simp only [submatrix_offSlope, submatrix_zero, Pi.zero_apply, ite_eq_left_iff, ne_eq]

/-- The projection fixes precisely the matrices vanishing between equal slopes. -/
theorem offSlope_eq_self_iff (X : Matrix I I V) :
    offSlope s X = X ↔ ∀ i j, s i = s j →
      X.submatrix (ιᵣ i) (ιᵣ j) = 0 := by
  rw [eq_iff_submatrix_eq]
  simp only [submatrix_offSlope, ite_eq_right_iff, eq_comm (a := (0 : Matrix _ _ V))]

@[simp] theorem offSlope_offSlope (X : Matrix I I V) :
    offSlope s (offSlope s X) = offSlope s X := by
  rw [offSlope_eq_self_iff]
  intro i j h
  rw [submatrix_offSlope, ite_eq_left h]

end Projection

/-- Deleting the equal-slope blocks commutes with every zero-preserving map. -/
@[simp] theorem map_offSlope {V W : Type*} [AddZeroClass V] [AddZeroClass W]
    (X : Matrix I I V) (f : V → W) (hf : f 0 = 0) :
    (offSlope s X).map f = offSlope s (X.map f) := by
  ext i j
  simp only [Matrix.map_apply, offSlope_apply, apply_ite f, hf]

@[simp] theorem offSlope_one {V : Type*} [AddZeroClass V] [One V] [DecidableEq I] :
    offSlope s (1 : Matrix I I V) = 0 := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- Right multiplication by a block model respects the projection. -/
@[simp] theorem offSlope_mul_blockDiagonal' {V : Type*} [NonUnitalNonAssocSemiring V]
    [∀ i, Fintype (r i)] [Fintype ι] [DecidableEq ι]
    (X : Matrix I I V) (D : ∀ i, Matrix (r i) (r i) V) :
    offSlope s (X * blockDiagonal' D) = offSlope s X * blockDiagonal' D := by
  rw [eq_iff_submatrix_eq]
  intro i j
  rw [submatrix_offSlope, submatrix_mul_blockDiagonal', submatrix_mul_blockDiagonal',
    submatrix_offSlope]
  split <;> simp

/-- A multiplier supported within each slope leaves the model supported
within each slope, even when a slope consists of several blocks. -/
theorem offSlope_one_add_mul_blockDiagonal' {V : Type*} [NonAssocSemiring V]
    [∀ i, DecidableEq (r i)]
    [∀ i, Fintype (r i)] [Fintype ι] [DecidableEq ι]
    {X : Matrix I I V} (hx : offSlope s X = 0)
    (D : ∀ i, Matrix (r i) (r i) V) :
    offSlope s ((1 + X) * blockDiagonal' D) = 0 := by
  rw [offSlope_mul_blockDiagonal', map_add, hx, offSlope_one, add_zero, Matrix.zero_mul]

/-- Equal-label support is closed under multiplication, even when several blocks
share a label. -/
theorem offSlope_mul_eq_zero {V : Type*} [NonUnitalNonAssocSemiring V] [Fintype I]
    {X Y : Matrix I I V} (hx : offSlope s X = 0) (hy : offSlope s Y = 0) :
    offSlope s (X * Y) = 0 := by
  ext i j
  rw [offSlope_apply, Matrix.zero_apply]
  split
  · rfl
  next h =>
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases he : s i.1 = s k.1
    · have hkj : s k.1 ≠ s j.1 := he ▸ h
      have hy' := congrArg (fun M ↦ M k j) hy
      simp only [offSlope_apply, ite_eq_right hkj, Matrix.zero_apply] at hy'
      rw [hy', mul_zero]
    · have hx' := congrArg (fun M ↦ M i k) hx
      simp only [offSlope_apply, ite_eq_right he, Matrix.zero_apply] at hx'
      rw [hx', zero_mul]

end TauCeti.LaurentSeries
