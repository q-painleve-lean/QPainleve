/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Data.Matrix.Block.Projection
public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Cyclic.Block
public import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-! # Entry weights for block cutoffs -/

public section

open scoped LaurentSeries
open Matrix HahnSeries

namespace TauCeti.LaurentSeries

variable {ι : Type*} (m : ι → ℕ)

local notation "I" => (Σ i, ZMod (m i))

section Cutoffs

variable {m}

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

/-- Removing all blocks with equal labels preserves every system of block cutoffs. -/
theorem noncompactPart_mem_blockCutoffs
    {L : Type*} [DecidableEq L] (s : ι → L)
    {d : ι → ι → ℚ} {X : Matrix I I (HahnSeries ℤ V)} (hx : X ∈ blockCutoffs S V m d) :
    noncompactPart (s ∘ Sigma.fst) X ∈ blockCutoffs S V m d := by
  rw [mem_blockCutoffs_iff] at hx ⊢
  intro i j
  rw [submatrix_noncompactPart]
  split
  · exact Submodule.zero_mem _
  · exact hx i j

/-- The underlying set of a cutoff lattice is a blockwise constraint. -/
theorem coe_blockCutoffs (d : ι → ι → ℚ) :
    (blockCutoffs S V m d : Set (Matrix I I (HahnSeries ℤ V))) =
      {X | ∀ i j, X.submatrix (@Sigma.mk ι (fun k ↦ ZMod (m k)) i)
        (@Sigma.mk ι (fun k ↦ ZMod (m k)) j) ∈
        cyclicMatrixLattice S V (m i) (m j) (d i j)} :=
  Set.ext fun _ ↦ mem_blockCutoffs_iff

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

variable (S V : Type*) [Semiring S] [AddCommMonoid V] [Module S V]

/-- The offset of a cyclic vector in its block. -/
def cyclicBlockOffset (x : Σ i, ZMod (m i)) : ℚ := x.2.val / (m x.1 : ℚ)

@[simp] theorem cyclicBlockOffset_apply (x : I) :
    cyclicBlockOffset m x = x.2.val / (m x.1 : ℚ) := by rfl

/-- Move a separate loss on each block into the entry weights. -/
theorem blockCutoffs_eq_weightedMatrixLattice (c : ℚ) (loss : ι → ι → ℚ) :
    blockCutoffs S V m (fun i j ↦ c - loss i j) =
      weightedMatrixLattice S V (fun p : I × I ↦
        cyclicBlockOffset m p.1 - cyclicBlockOffset m p.2 + loss p.1.1 p.2.1) c := by
  ext X
  simp only [mem_blockCutoffs_iff, cyclicMatrixLattice_eq_weightedMatrixLattice,
    mem_weightedMatrixLattice_iff, cyclicWeight_apply, submatrix_apply,
    lt_sub_iff_add_lt, add_assoc, Sigma.forall, cyclicBlockOffset_apply]
  exact ⟨fun h i s j t ↦ h i j s t, fun h i j s t ↦ h i s j t⟩

/-- A common block threshold is the filtration by differences of cyclic offsets. -/
theorem blockCutoffs_const_eq_weightedMatrixLattice (c : ℚ) :
    blockCutoffs S V m (fun _ _ ↦ c) =
      weightedMatrixLattice S V (fun p ↦ cyclicBlockOffset m p.1 - cyclicBlockOffset m p.2) c := by
  simpa only [sub_zero, add_zero] using
    blockCutoffs_eq_weightedMatrixLattice m S V c (fun _ _ ↦ 0)

section Coefficients

variable {m} {R T : Type*} [Semiring R] [Semiring T]

/-- A coefficient homomorphism preserves all blockwise order bounds. -/
theorem mapRingHom_mem_blockCutoffs (f : R →+* T) {X : Matrix I I R⸨X⸩} {d : ι → ι → ℚ}
    (h : X ∈ blockCutoffs R R m d) :
    X.map (mapRingHom f : R⸨X⸩ →+* T⸨X⸩) ∈ blockCutoffs T T m d := by
  simp only [mem_blockCutoffs_iff, cyclicMatrixLattice_eq_weightedMatrixLattice,
    mem_weightedMatrixLattice_iff, submatrix_apply] at h ⊢
  intro i j s t k hk
  rw [Matrix.map_apply, mapRingHom_apply]
  exact (congrArg f (h i j s t k hk)).trans f.map_zero

end Coefficients

/-- Cyclic offsets lie in the half-open unit interval. -/
theorem cyclicBlockOffset_mem_Ico (x : I) : cyclicBlockOffset m x ∈ Set.Ico (0 : ℚ) 1 := by
  obtain ⟨i, s⟩ := x
  simp only [cyclicBlockOffset_apply]
  by_cases h : m i = 0
  · simp [h]
  have : NeZero (m i) := ⟨h⟩
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_lt_one (by exact_mod_cast NeZero.pos (m i))).mpr (by exact_mod_cast s.val_lt)⟩

/-- Ordinary order at least one above the threshold suffices for
the weighted cutoff. -/
theorem matrix_lattice_le_blockCutoffs_const {N : ℤ} {c : ℚ} (h : c + 1 ≤ N) :
    (lattice S V N).matrix ≤ blockCutoffs S V m (fun _ _ ↦ c) := by
  rw [blockCutoffs_const_eq_weightedMatrixLattice]
  intro X hx
  rw [mem_weightedMatrixLattice_iff_forall_mem_lattice]
  intro i j
  apply lattice_antitone _ (hx i j)
  rw [Int.ceil_le]
  have hi := (cyclicBlockOffset_mem_Ico m i).1
  have hj := (cyclicBlockOffset_mem_Ico m j).2
  linarith

/-- Conversely the weighted cutoff implies ordinary order at least
the floor of the threshold, entry by entry. -/
theorem blockCutoffs_const_le_matrix_lattice (c : ℚ) :
    blockCutoffs S V m (fun _ _ ↦ c) ≤ (lattice S V ⌊c⌋).matrix := by
  rw [blockCutoffs_const_eq_weightedMatrixLattice]
  intro X hx i j
  rw [mem_weightedMatrixLattice_iff_forall_mem_lattice] at hx
  apply lattice_antitone _ (hx i j)
  have hi := (cyclicBlockOffset_mem_Ico m i).2
  have hj := (cyclicBlockOffset_mem_Ico m j).1
  have ht := Int.le_ceil (c - (cyclicBlockOffset m i - cyclicBlockOffset m j))
  have hs : (⌊c⌋ : ℚ) < (⌈c - (cyclicBlockOffset m i - cyclicBlockOffset m j)⌉ : ℚ) + 1 :=
    by linarith [Int.floor_le c]
  exact Int.lt_add_one_iff.mp (by exact_mod_cast hs)

end TauCeti.LaurentSeries
