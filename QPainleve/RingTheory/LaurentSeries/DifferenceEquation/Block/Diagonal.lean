/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Data.Matrix.BlockBijection
public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.PrimitivePair
public import TauCeti.LinearAlgebra.Matrix.Block.Resolvent
import TauCeti.Data.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Twisted conjugation on a sum of primitive endpoint blocks

The cutoff on each rectangular block depends on the slopes on its two sides.
All pairs can be solved simultaneously, including repeated copies.
-/

public section

open scoped LaurentSeries
open Matrix HahnSeries

namespace TauCeti.LaurentSeries

variable {ι : Type*} {m : ι → ℕ}

local notation "I" => (Σ i, ZMod (m i))
local notation "ιₘ" => @Sigma.mk ι (fun k ↦ ZMod (m k))

section Cutoffs

variable {S V : Type*} [Semiring S] [AddCommMonoid V] [Module S V]

/-- Entrywise lattice conditions for a sum of blocks, with a threshold
specified separately for every source and target. -/
def blockCutoffs (S V : Type*) [Semiring S] [AddCommMonoid V] [Module S V]
    (m : ι → ℕ) (d : ι → ι → ℚ) :
    Submodule S (Matrix (Σ i, ZMod (m i)) (Σ i, ZMod (m i)) (HahnSeries ℤ V)) :=
  (⨅ i, ⨅ j, (cyclicMatrixLattice S V (m i) (m j) (d i j)).comap
    (Matrix.submatrixLinearMap S (Sigma.mk i) (Sigma.mk j))).copy
      {X | ∀ i j, X.submatrix (Sigma.mk i) (Sigma.mk j) ∈
        cyclicMatrixLattice S V (m i) (m j) (d i j)} (by
          ext X
          simp)

@[simp] theorem mem_blockCutoffs_iff {d : ι → ι → ℚ} {X : Matrix I I (HahnSeries ℤ V)} :
    X ∈ blockCutoffs S V m d ↔ ∀ i j,
      X.submatrix (Sigma.mk i) (Sigma.mk j) ∈ cyclicMatrixLattice S V (m i) (m j) (d i j) :=
  Iff.rfl

theorem blockCutoffs_antitone : Antitone (blockCutoffs S V m) :=
  fun _ _ h _ hx i j ↦ cyclicMatrixLattice_antitone S (h i j) (hx i j)

/-- Two systems of cutoffs hold at once precisely at their pointwise maximum. -/
@[simp] theorem blockCutoffs_sup (S V : Type*) [Semiring S] [AddCommMonoid V] [Module S V]
    (m : ι → ℕ) (d e : ι → ι → ℚ) :
    blockCutoffs S V m (d ⊔ e) = blockCutoffs S V m d ⊓ blockCutoffs S V m e := by
  ext X
  simp only [Submodule.mem_inf, mem_blockCutoffs_iff, Pi.sup_apply,
    (cyclicMatrixLattice_antitone S).map_sup, forall_and]

/-- Interpret the shifted block cutoffs in the original coefficient convention. -/
theorem mem_blockCutoffs_offset_iff (S : Type*) [Semiring S] [Module S V]
    (ν : ℚ) (d : ι → ι → ℚ) (X : Matrix I I (HahnSeries ℤ V)) :
    X ∈ blockCutoffs S V m (fun i j ↦ d i j + (ν / m j - ν / m i)) ↔
      ∀ i j (s : ZMod (m i)) (t : ZMod (m j)) (k : ℤ),
        (k : ℚ) + ((s.val + ν) / m i - (t.val + ν) / m j) < d i j →
          (X ⟨i, s⟩ ⟨j, t⟩).coeff k = 0 := by
  simp only [mem_blockCutoffs_iff, mem_cyclicMatrixLattice_offset_iff, submatrix_apply]

end Cutoffs

/-- The diagonal model is invertible over the Laurent series semiring. -/
theorem isUnit_blockDiagonal'_cyclicMonomialMatrix {R : Type*} [CommSemiring R]
    [∀ i, NeZero (m i)] [Fintype ι] [DecidableEq ι] (a : ι → ℤ)
    (u : ∀ i, ZMod (m i) → Rˣ) :
    IsUnit (blockDiagonal' (fun i ↦ cyclicMonomialMatrix (a i) (u i))) := by
  rw [← blockDiagonal'RingHom_apply]
  exact IsUnit.map _ (Pi.isUnit_iff.mpr fun i ↦ isUnit_cyclicMonomialMatrix (a i) (u i))

variable {R : Type*} [CommRing R]
variable [∀ i, NeZero (m i)] [Fintype ι] [DecidableEq ι] (a : ι → ℤ)
    (u : ∀ i, ZMod (m i) → Rˣ) (q : Rˣ)

local notation "D" => blockDiagonal' (fun i ↦ cyclicMonomialMatrix (a i) (u i))

/-- The rectangular components of the full twisted conjugation. -/
theorem submatrix_cyclic_conjugation (X : Matrix I I R⸨X⸩) (i j : ι) :
    (D * X.map (rescale q) * D⁻¹).submatrix (ιₘ i) (ιₘ j) =
      cyclicMatrixShift (a i) (a j) (u i) (u j) q (X.submatrix (ιₘ i) (ιₘ j)) := by
  rw [inv_blockDiagonal' (fun i ↦ isUnit_cyclicMonomialMatrix (a i) (u i)),
    submatrix_mul_blockDiagonal', submatrix_blockDiagonal'_mul, cyclicMatrixShift_apply]
  rfl

/-- The inverse twist works blockwise as well. -/
theorem submatrix_cyclic_conjugation_symm (X : Matrix I I R⸨X⸩) (i j : ι) :
    ((D⁻¹ * X * D).map (rescale q⁻¹)).submatrix (ιₘ i) (ιₘ j) =
      (cyclicMatrixShift (a i) (a j) (u i) (u j) q).symm (X.submatrix (ιₘ i) (ιₘ j)) := by
  rw [inv_blockDiagonal' (fun i ↦ isUnit_cyclicMonomialMatrix (a i) (u i)),
    cyclicMatrixShift_symm_apply, submatrix_map, submatrix_mul_blockDiagonal',
    submatrix_blockDiagonal'_mul]

variable (ha : ∀ i, IsUnit (a i : ZMod (m i))) (d : ι → ι → ℚ)
  (h : ∀ i j, FullProductCondition (a i) (a j) (u i) (u j) q (d i j))

include ha h

/-- Solve the forward difference on the entire block diagonal model.
Each pair has its own cutoff and its own loss of precision. -/
theorem bijOn_sub_cyclic_conjugation :
    Set.BijOn (fun X : Matrix I I R⸨X⸩ ↦ X - D * X.map (rescale q) * D⁻¹)
      (blockCutoffs R R m d) (blockCutoffs R R m fun i j ↦
        d i j + min 0 ((a i : ℚ) / m i - (a j : ℚ) / m j)) := by
  apply Matrix.bijOn_of_submatrix
    (f := fun i j X ↦ X - cyclicMatrixShift (a i) (a j) (u i) (u j) q X)
  · intro X i j
    rw [← submatrix_cyclic_conjugation]; rfl
  · intro i j
    exact (h i j).bijOn_sub (ha i) (ha j)

/-- Solve the reverse difference on the entire block diagonal model. -/
theorem bijOn_cyclic_conjugation_symm_sub :
    Set.BijOn (fun X : Matrix I I R⸨X⸩ ↦ (D⁻¹ * X * D).map (rescale q⁻¹) - X)
      (blockCutoffs R R m d) (blockCutoffs R R m fun i j ↦
        d i j + min 0 ((a j : ℚ) / m j - (a i : ℚ) / m i)) := by
  apply Matrix.bijOn_of_submatrix
    (f := fun i j X ↦ (cyclicMatrixShift (a i) (a j) (u i) (u j) q).symm X - X)
  · intro X i j
    rw [← submatrix_cyclic_conjugation_symm]; rfl
  · intro i j
    exact (h i j).bijOn_symm_sub (ha i) (ha j)

/-- The two reverse-difference solutions agree even when the two systems
of block bounds are not globally comparable. In particular this applies
to the offsets zero and one. -/
theorem eq_of_cyclic_conjugation_symm_sub {e : ι → ι → ℚ}
    (he : ∀ i j, FullProductCondition (a i) (a j) (u i) (u j) q (e i j))
    {X Y : Matrix I I R⸨X⸩} (hx : X ∈ blockCutoffs R R m d) (hy : Y ∈ blockCutoffs R R m e)
    (hxy : (D⁻¹ * X * D).map (rescale q⁻¹) - X = (D⁻¹ * Y * D).map (rescale q⁻¹) - Y) :
    X = Y := by
  have hm (i j : ι) : FullProductCondition (a i) (a j) (u i) (u j) q ((d ⊓ e) i j) :=
    min_rec' (fun c ↦ FullProductCondition (a i) (a j) (u i) (u j) q c) (h i j) (he i j)
  exact (bijOn_cyclic_conjugation_symm_sub a u q ha _ hm).injOn
    (blockCutoffs_antitone inf_le_left hx) (blockCutoffs_antitone inf_le_right hy) hxy

end TauCeti.LaurentSeries
