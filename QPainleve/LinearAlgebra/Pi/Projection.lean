/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Pi.RestrictProj
import TauCeti.LinearAlgebra.Pi.Map
import TauCeti.LinearAlgebra.Pi.Blocks

/-! # Projections onto selected factors of a dependent product -/

public noncomputable section

namespace LinearMap

variable (R : Type*) [Semiring R] {ι κ : Type*} (M : ι → Type*) [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)]

open TauCeti (restrictProj)

open Classical in
private theorem restrictProj_eq_piMap (s : Set ι) :
    restrictProj (M := M) R (fun i ↦ i ∈ s) =
      piMap fun i ↦ if i ∈ s then LinearMap.id else 0 := by
  ext x i
  by_cases hi : i ∈ s <;> simp [piMap, hi]

variable {s : Set ι} {i : ι}

@[simp] theorem restrictProj_false :
    restrictProj (M := M) R (fun _ ↦ False) = 0 := by
  ext x i
  simp

@[simp] theorem restrictProj_true :
    restrictProj (M := M) R (fun _ ↦ True) = LinearMap.id := by
  ext x i
  simp

open Classical in
/-- Complementary coordinate projections sum to the identity. -/
@[simp] theorem restrictProj_add_compl (s : Set ι) :
    restrictProj (M := M) R (fun i ↦ i ∈ s) +
      restrictProj (M := M) R (fun i ↦ i ∈ sᶜ) = LinearMap.id := by
  ext x i
  by_cases hi : i ∈ s <;> simp [hi]

open Classical in
/-- Composing two coordinate projections keeps their intersection. -/
@[simp] theorem restrictProj_comp (s t : Set ι) :
    restrictProj (M := M) R (fun i ↦ i ∈ s) ∘ₗ
      restrictProj (M := M) R (fun i ↦ i ∈ t) =
        restrictProj (M := M) R (fun i ↦ i ∈ (s ∩ t)) := by
  apply LinearMap.ext
  intro x
  funext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]

open Classical in
/-- The selected coordinates are characterized by vanishing off the set. -/
theorem range_restrictProj (s : Set ι) :
    range (restrictProj (M := M) R (fun i ↦ i ∈ s)) =
      ⨅ i ∈ sᶜ, ker (proj i : (∀ i, M i) →ₗ[R] M i) := by
  rw [restrictProj_eq_piMap, range_piMap]
  ext x
  simp only [Submodule.mem_pi, Set.mem_univ, forall_true_left, Submodule.mem_iInf, mem_ker,
    proj_apply, Set.mem_compl_iff]
  apply forall_congr' fun i ↦ ?_
  by_cases hi : i ∈ s <;> simp [hi]

open Classical in
/-- For a finite set the range is the sum of the selected summands. -/
theorem range_restrictProj_eq_iSup [DecidableEq ι] (hs : s.Finite) :
    range (restrictProj (M := M) R (fun i ↦ i ∈ s)) = ⨆ i ∈ s, range (single R M i) := by
  rw [range_restrictProj, iSup_range_single_eq_iInf_ker_proj R M isCompl_compl hs]

variable {R M} [DecidableEq ι]

open Classical in
@[simp] theorem restrictProj_single_of_mem (hi : i ∈ s) (x : M i) :
    restrictProj (M := M) R (fun i ↦ i ∈ s) (Pi.single i x) =
      Pi.single i x := by
  change (restrictProj (M := M) R (fun i ↦ i ∈ s) ∘ₗ single R M i) x = _
  rw [restrictProj_eq_piMap, piMap_comp_single, ite_eq_left hi]
  rfl

open Classical in
@[simp] theorem restrictProj_single_of_notMem (hi : i ∉ s) (x : M i) :
    restrictProj (M := M) R (fun i ↦ i ∈ s) (Pi.single i x) = 0 := by
  change (restrictProj (M := M) R (fun i ↦ i ∈ s) ∘ₗ single R M i) x = _
  rw [restrictProj_eq_piMap, piMap_comp_single, ite_eq_right hi]
  simp

variable {N : κ → Type*} [∀ j, AddCommMonoid (N j)] [∀ j, Module R (N j)]

open Classical in
/-- A map on a finite product respects a pair of projectors exactly
when every block crossing the two partitions is zero. -/
theorem comp_restrictProj_eq_iff [Finite ι] (f : (∀ i, M i) →ₗ[R] (∀ j, N j))
    (s : Set ι) (t : Set κ) :
    f ∘ₗ restrictProj (M := M) R (fun i ↦ i ∈ s) =
      restrictProj (M := N) R (fun j ↦ j ∈ t) ∘ₗ f ↔
      ∀ i j, ¬ (i ∈ s ↔ j ∈ t) → proj j ∘ₗ f ∘ₗ single R M i = 0 := by
  let := Fintype.ofFinite ι
  rw [← ofBlocks_proj_comp_comp_single f, restrictProj_eq_piMap, restrictProj_eq_piMap,
    ofBlocks_comp_piMap,
    piMap_comp_ofBlocks, ofBlocks_injective.eq_iff, funext_iff]
  apply forall_congr' fun i ↦ ?_
  rw [funext_iff]
  apply forall_congr' fun j ↦ ?_
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ t <;> simp [hi, hj, eq_comm]

end LinearMap
