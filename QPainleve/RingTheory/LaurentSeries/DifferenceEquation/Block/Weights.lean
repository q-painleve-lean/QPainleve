/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Block.Diagonal

/-! # Entry weights for block cutoffs -/

public section

open scoped LaurentSeries
open Matrix HahnSeries

namespace TauCeti.LaurentSeries

variable {ι : Type*} (m : ι → ℕ)

local notation "I" => (Σ i, ZMod (m i))

variable (S V : Type*) [Semiring S] [AddCommMonoid V] [Module S V]

/-- The offset of a cyclic vector in its block. -/
def cyclicBlockOffset (x : Σ i, ZMod (m i)) : ℚ := x.2.val / (m x.1 : ℚ)

@[simp] theorem cyclicBlockOffset_mk (i : ι) (s : ZMod (m i)) :
    cyclicBlockOffset m ⟨i, s⟩ = s.val / (m i : ℚ) := by rw [cyclicBlockOffset]

/-- Move a separate loss on each block into the entry weights. -/
theorem blockCutoffs_eq_weightedMatrixLattice (c : ℚ) (loss : ι → ι → ℚ) :
    blockCutoffs S V m (fun i j ↦ c - loss i j) =
      weightedMatrixLattice S V (fun p : I × I ↦
        cyclicBlockOffset m p.1 - cyclicBlockOffset m p.2 + loss p.1.1 p.2.1) c := by
  ext X
  simp only [mem_blockCutoffs_iff, cyclicMatrixLattice_eq_weightedMatrixLattice,
    mem_weightedMatrixLattice_iff, cyclicWeight_apply, submatrix_apply,
    lt_sub_iff_add_lt, add_assoc, Sigma.forall, cyclicBlockOffset_mk]
  exact ⟨fun h i s j t ↦ h i j s t, fun h i j s t ↦ h i s j t⟩

/-- A common block threshold is the filtration by differences of cyclic offsets. -/
theorem blockCutoffs_const_eq_weightedMatrixLattice (c : ℚ) :
    blockCutoffs S V m (fun _ _ ↦ c) =
      weightedMatrixLattice S V (fun p ↦ cyclicBlockOffset m p.1 - cyclicBlockOffset m p.2) c := by
  simpa only [sub_zero, add_zero] using
    blockCutoffs_eq_weightedMatrixLattice m S V c (fun _ _ ↦ 0)

section Coefficients

variable {m} {R T : Type*} [CommRing R] [CommRing T]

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

variable [∀ i, NeZero (m i)]

/-- Cyclic offsets lie in the half-open unit interval. -/
theorem cyclicBlockOffset_mem_Ico (x : I) : cyclicBlockOffset m x ∈ Set.Ico (0 : ℚ) 1 := by
  obtain ⟨i, s⟩ := x
  rw [cyclicBlockOffset_mk]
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
