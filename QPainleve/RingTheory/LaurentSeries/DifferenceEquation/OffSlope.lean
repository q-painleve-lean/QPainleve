/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.BlockDiagonal
public import TauCeti.LinearAlgebra.Matrix.Block.DiagonalPart
import TauCeti.Data.Matrix.Block

/-!
# Twisted differences between blocks of distinct slopes

Projecting away the equal-slope blocks before twisted conjugation makes the
difference operator the identity on those blocks. Thus neither primitivity
nor a nonresonance test is needed to invert the difference.
-/

public section

open scoped LaurentSeries
open Matrix HahnSeries

namespace TauCeti.LaurentSeries

variable {ι : Type*} (m : ι → ℕ)

local notation "I" => (Σ i, ZMod (m i))
local notation "ιₘ" => @Sigma.mk ι (fun k ↦ ZMod (m k))

section Projection

variable (a : ι → ℤ) {V : Type*} [AddGroup V]

/-- Keep exactly the rectangular blocks between different slopes. -/
def offSlope : Matrix I I V →+ Matrix I I V where
  toFun X := X - X.blockDiagonalPart (fun i ↦ (a i.1 : ℚ) / m i.1)
  map_zero' := by ext i j; simp
  map_add' X Y := by
    ext i j
    by_cases h : (a i.1 : ℚ) / m i.1 = (a j.1 : ℚ) / m j.1 <;> simp [h]

@[simp]
theorem offSlope_apply (X : Matrix I I V) (i j : I) :
    offSlope m a X i j =
      if (a i.1 : ℚ) / m i.1 = (a j.1 : ℚ) / m j.1 then 0 else X i j := by
  by_cases h : (a i.1 : ℚ) / m i.1 = (a j.1 : ℚ) / m j.1 <;> simp [offSlope, h]

/-- The projection acts on a whole rectangular block at once. -/
theorem submatrix_offSlope (X : Matrix I I V) (i j : ι) :
    (offSlope m a X).submatrix (ιₘ i) (ιₘ j) =
      if (a i : ℚ) / m i = (a j : ℚ) / m j then 0 else X.submatrix (ιₘ i) (ιₘ j) := by
  by_cases h : (a i : ℚ) / m i = (a j : ℚ) / m j <;> ext <;> simp [h]

omit [AddGroup V] in
private theorem eq_iff_submatrix_eq {X Y : Matrix I I V} :
    X = Y ↔ ∀ i j, X.submatrix (ιₘ i) (ιₘ j) = Y.submatrix (ιₘ i) (ιₘ j) := by
  constructor
  · rintro rfl i j
    rfl
  · intro h
    ext ⟨i, s⟩ ⟨j, t⟩
    exact Matrix.ext_iff.mpr (h i j) s t

/-- The kernel consists of matrices supported on equal-slope blocks. -/
theorem offSlope_eq_zero_iff (X : Matrix I I V) :
    offSlope m a X = 0 ↔ ∀ i j, (a i : ℚ) / m i ≠ (a j : ℚ) / m j →
      X.submatrix (ιₘ i) (ιₘ j) = 0 := by
  rw [eq_iff_submatrix_eq m]
  simp only [submatrix_offSlope, submatrix_zero, Pi.zero_apply, ite_eq_left_iff, ne_eq]

/-- The projection fixes precisely the matrices vanishing between equal slopes. -/
theorem offSlope_eq_self_iff (X : Matrix I I V) :
    offSlope m a X = X ↔ ∀ i j, (a i : ℚ) / m i = (a j : ℚ) / m j →
      X.submatrix (ιₘ i) (ιₘ j) = 0 := by
  rw [eq_iff_submatrix_eq m]
  simp only [submatrix_offSlope, ite_eq_right_iff, eq_comm (a := (0 : Matrix _ _ V))]

@[simp] theorem offSlope_offSlope (X : Matrix I I V) :
    offSlope m a (offSlope m a X) = offSlope m a X := by
  rw [offSlope_eq_self_iff]
  intro i j h
  rw [submatrix_offSlope, ite_eq_left h]

end Projection

variable {m} (a : ι → ℤ)

/-- Deleting the equal-slope blocks commutes with every zero-preserving map. -/
theorem map_offSlope {V W : Type*} [AddGroup V] [AddGroup W]
    (X : Matrix I I V) (f : V → W) (hf : f 0 = 0) :
    (offSlope m a X).map f = offSlope m a (X.map f) := by
  ext i j
  simp only [Matrix.map_apply, offSlope_apply, apply_ite f, hf]

@[simp] theorem offSlope_one {V : Type*} [AddGroup V] [One V] [DecidableEq ι] :
    offSlope m a (1 : Matrix I I V) = 0 := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- Right multiplication by a block model respects the projection. -/
theorem offSlope_mul_blockDiagonal' {V : Type*} [NonUnitalNonAssocRing V]
    [∀ i, NeZero (m i)] [Fintype ι] [DecidableEq ι]
    (X : Matrix I I V) (D : ∀ i, Matrix (ZMod (m i)) (ZMod (m i)) V) :
    offSlope m a (X * blockDiagonal' D) = offSlope m a X * blockDiagonal' D := by
  rw [eq_iff_submatrix_eq]
  intro i j
  rw [submatrix_offSlope, submatrix_mul_blockDiagonal', submatrix_mul_blockDiagonal',
    submatrix_offSlope]
  split <;> simp

/-- A multiplier supported within each slope leaves the model supported
within each slope, even when a slope consists of several blocks. -/
theorem offSlope_one_add_mul_blockDiagonal' {V : Type*} [NonAssocRing V]
    [∀ i, NeZero (m i)] [Fintype ι] [DecidableEq ι]
    {X : Matrix I I V} (hx : offSlope m a X = 0)
    (D : ∀ i, Matrix (ZMod (m i)) (ZMod (m i)) V) :
    offSlope m a ((1 + X) * blockDiagonal' D) = 0 := by
  rw [offSlope_mul_blockDiagonal', map_add, hx, offSlope_one, add_zero, Matrix.zero_mul]

/-- Removing the equal-slope blocks preserves every system of block cutoffs. -/
theorem offSlope_mem_blockCutoffs {S V : Type*} [Semiring S] [AddCommGroup V] [Module S V]
    {d : ι → ι → ℚ} {X : Matrix I I (HahnSeries ℤ V)} (hx : X ∈ blockCutoffs S V m d) :
    offSlope m a X ∈ blockCutoffs S V m d := by
  rw [mem_blockCutoffs_iff] at hx ⊢
  intro i j
  rw [submatrix_offSlope]
  split
  · exact Submodule.zero_mem _
  · exact hx i j

variable {R : Type*} [CommRing R] [∀ i, NeZero (m i)] [Fintype ι] [DecidableEq ι]
    (u : ∀ i, ZMod (m i) → Rˣ) (q : Rˣ) (d : ι → ι → ℚ)

local notation "D" => blockDiagonal' (fun i ↦ cyclicMonomialMatrix (a i) (u i))

/-- Solve the twisted difference between distinct slopes while passing the
equal-slope blocks through unchanged. The cutoff loss is the negative part
of the slope gap on each block. -/
theorem bijOn_sub_cyclic_conjugation_offSlope :
    Set.BijOn (fun X : Matrix I I R⸨X⸩ ↦ X - D * (offSlope m a X).map (rescale q) * D⁻¹)
      (blockCutoffs R R m d) (blockCutoffs R R m fun i j ↦
        d i j + min 0 ((a i : ℚ) / m i - (a j : ℚ) / m j)) := by
  have hcut (c : ι → ι → ℚ) : (blockCutoffs R R m c : Set (Matrix I I R⸨X⸩)) =
      {X | ∀ i j, X.submatrix (ιₘ i) (ιₘ j) ∈ cyclicMatrixLattice R R (m i) (m j) (c i j)} :=
    Set.ext fun _ ↦ mem_blockCutoffs_iff
  rw [hcut, hcut]
  apply Matrix.bijOn_of_submatrix
    (f := fun i j X ↦ X - cyclicMatrixShift (a i) (a j) (u i) (u j) q
      (if (a i : ℚ) / m i = (a j : ℚ) / m j then 0 else X))
  · intro X i j
    simp only [submatrix_sub, Pi.sub_apply, submatrix_cyclic_conjugation, submatrix_offSlope]
  · intro i j
    by_cases h : (a i : ℚ) / m i = (a j : ℚ) / m j
    · simp only [h, ↓reduceIte, map_zero, sub_zero, sub_self, min_self, add_zero]
      exact Set.bijOn_id _
    · simpa only [ite_eq_right h, cyclicMatrixShift_apply] using
        bijOn_sub_cyclicMonomialMatrix_mul_map_rescale_mul_inv (a i) (a j) (u i) (u j) q h (d i j)

end TauCeti.LaurentSeries
