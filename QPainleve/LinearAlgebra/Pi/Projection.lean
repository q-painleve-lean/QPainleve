/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Pi.Map

/-! # Projections onto selected factors of a dependent product -/

public noncomputable section

namespace LinearMap

variable (R : Type*) [Semiring R] {ι κ : Type*} (M : ι → Type*) [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)]

/-- Keep the factors indexed by a set and set all other coordinates to zero. -/
def piProject (s : Set ι) : Module.End R (∀ i, M i) := by
  classical
  exact piMap fun i ↦ if i ∈ s then LinearMap.id else 0

variable {R M} {s : Set ι} {i : ι}

@[simp] theorem piProject_apply_of_mem (hi : i ∈ s) (x : ∀ i, M i) :
    piProject R M s x i = x i := by
  classical
  simp [piProject, piMap, hi]

@[simp] theorem piProject_apply_of_notMem (hi : i ∉ s) (x : ∀ i, M i) :
    piProject R M s x i = 0 := by
  classical
  simp [piProject, piMap, hi]

variable (R M)

@[simp] theorem piProject_empty : piProject R M ∅ = 0 := by
  ext x i
  simp

@[simp] theorem piProject_univ : piProject R M Set.univ = LinearMap.id := by
  ext x i
  simp

/-- Complementary coordinate projections sum to the identity. -/
@[simp] theorem piProject_add_compl (s : Set ι) :
    piProject R M s + piProject R M sᶜ = LinearMap.id := by
  ext x i
  by_cases hi : i ∈ s <;> simp [hi]

/-- Composing two coordinate projections keeps their intersection. -/
@[simp] theorem piProject_comp (s t : Set ι) :
    piProject R M s ∘ₗ piProject R M t = piProject R M (s ∩ t) := by
  apply LinearMap.ext
  intro x
  funext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [piProject, piMap, hs, ht]

/-- The selected coordinates are characterized by vanishing off the set. -/
theorem range_piProject (s : Set ι) :
    range (piProject R M s) = ⨅ i ∈ sᶜ, ker (proj i : (∀ i, M i) →ₗ[R] M i) := by
  ext x
  simp only [Submodule.mem_iInf, mem_ker, proj_apply, Set.mem_compl_iff]
  constructor
  · rintro ⟨y, rfl⟩ i hi
    exact piProject_apply_of_notMem hi y
  · intro h
    refine ⟨x, ?_⟩
    funext i
    by_cases hi : i ∈ s
    · exact piProject_apply_of_mem hi x
    · exact (piProject_apply_of_notMem hi x).trans (h i hi).symm

/-- For a finite set the range is the sum of the selected summands. -/
theorem range_piProject_eq_iSup [DecidableEq ι] (hs : s.Finite) :
    range (piProject R M s) = ⨆ i ∈ s, range (single R M i) := by
  rw [range_piProject, iSup_range_single_eq_iInf_ker_proj R M isCompl_compl hs]

variable {R M} [DecidableEq ι]

@[simp] theorem piProject_single_of_mem (hi : i ∈ s) (x : M i) :
    piProject R M s (Pi.single i x) = Pi.single i x := by
  classical
  change (piProject R M s ∘ₗ single R M i) x = _
  rw [piProject, piMap_comp_single, ite_eq_left hi]
  rfl

@[simp] theorem piProject_single_of_notMem (hi : i ∉ s) (x : M i) :
    piProject R M s (Pi.single i x) = 0 := by
  classical
  change (piProject R M s ∘ₗ single R M i) x = _
  rw [piProject, piMap_comp_single, ite_eq_right hi]
  simp

variable {N : κ → Type*} [∀ j, AddCommMonoid (N j)] [∀ j, Module R (N j)]

/-- A map on a finite product respects a pair of projectors exactly
when every block crossing the two partitions is zero. -/
theorem comp_piProject_eq_iff [Finite ι] (f : (∀ i, M i) →ₗ[R] (∀ j, N j))
    (s : Set ι) (t : Set κ) :
    f ∘ₗ piProject R M s = piProject R N t ∘ₗ f ↔
      ∀ i j, ¬ (i ∈ s ↔ j ∈ t) → proj j ∘ₗ f ∘ₗ single R M i = 0 := by
  rw [LinearMap.pi_ext_iff]
  constructor
  · intro h i j hij
    apply LinearMap.ext
    intro x
    have e := congrFun (h i x) j
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ t <;> simp [hi, hj] at hij
    · simpa [piProject_single_of_mem hi, hj] using e
    · simpa [piProject_single_of_notMem hi, hj] using e.symm
  · intro h i x
    funext j
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ t
    · simp [piProject_single_of_mem hi, hj]
    · rw [comp_apply, piProject_single_of_mem hi, comp_apply, piProject_apply_of_notMem hj]
      exact LinearMap.congr_fun (h i j (by simp [hi, hj])) x
    · rw [comp_apply, piProject_single_of_notMem hi, map_zero, Pi.zero_apply, comp_apply,
        piProject_apply_of_mem hj]
      exact (LinearMap.congr_fun (h i j (by simp [hi, hj])) x).symm
    · simp [piProject_single_of_notMem hi, hj]

end LinearMap
