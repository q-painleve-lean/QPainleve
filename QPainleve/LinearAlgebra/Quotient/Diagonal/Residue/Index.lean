/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Residue.Basic
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Defect

/-! # The maximum index at fixed residue images

Fix two rows and a comparison subspace `H`. Compare all
subspaces `S` that have the same residue images as `H` on the other rows
and have the same intersection with `H` as with the two selected rows. The two losses are
automatically finite as soon as the diagonal on `S` has finite cokernel
and the remaining diagonal on `H` has finite kernel.
-/

public section

open LinearMap Module

namespace Submodule

variable {ι K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]
    (P : ι → Submodule K M) (S H : Submodule K M) {a b : ι}
    (hab : a ≠ b)

local notation "T" => {i : ι // ¬ (i = a ∨ i = b)}
local notation "Q" => (fun i : T ↦ P (Subtype.val i))
local notation "A" => (fun i : ι ↦ Submodule.comap (Submodule.subtype S) (P i))
local notation "C" => (fun i : T ↦ Submodule.comap (Submodule.subtype H) (Q i))
local notation "D" => LinearMap.pi (fun i : ι ↦ mkQ (A i))
local notation "F" => LinearMap.pi (fun i : T ↦ mkQ (C i))
local notation "B" => A a ⊔ A b

include hab

section

variable (hs : S ⊓ (P a ⊓ P b) = S ⊓ H)
    (hr : ∀ i, i ≠ a → i ≠ b → S.map (P i).mkQ = H.map (P i).mkQ)

include hs hr

/-- The diagonal index is the remaining index on `H`, less the missing
part of `H` and the obstruction to splitting the two rows on `S`. -/
theorem finite_and_diagonalIndex_eq_sub_sub_of_map_mkQ_eq
    [FiniteDimensional K (ker (F))]
    [FiniteDimensional K ((∀ i, S ⧸ A i) ⧸ LinearMap.range (D))] :
    FiniteDimensional K (ker (D)) ∧
    diagonalIndex P S = diagonalIndex Q H - finrank K (H ⧸ S.comap H.subtype) -
      finrank K (S ⧸ (B)) := by
  obtain ⟨hb, hl, hf⟩ :=
    (finite_quotient_range_pi_mkQ_iff_of_map_mkQ_eq P S H hs hr hab).mp inferInstance
  obtain ⟨j, e, hj, hj', he⟩ := exists_pair_comparison_of_map_mkQ_eq P S H hs hr
  rw [← hj'] at hl ⊢
  obtain ⟨hk, -, h⟩ := finite_and_diagonalIndex_eq_sub_sub_of_pair P S hab e he hj
  rw [diagonalIndex_def Q]
  exact ⟨hk, h⟩

/-- Attainment requires precisely inclusion of the entire comparison
subspace and generation by the two induced steps. -/
theorem diagonalIndex_eq_iff_of_map_mkQ_eq
    [FiniteDimensional K (ker (F))]
    [FiniteDimensional K ((∀ i, S ⧸ A i) ⧸ LinearMap.range (D))] :
    diagonalIndex P S = diagonalIndex Q H ↔ H ≤ S ∧ S ⊓ P a ⊔ S ⊓ P b = S := by
  obtain ⟨hb, hl, hf⟩ :=
    (finite_quotient_range_pi_mkQ_iff_of_map_mkQ_eq P S H hs hr hab).mp inferInstance
  obtain ⟨j, e, hj, hj', he⟩ := exists_pair_comparison_of_map_mkQ_eq P S H hs hr
  rw [← hj'] at hl
  rw [diagonalIndex_def Q, diagonalIndex_eq_index_iff_of_pair P S hab e he hj,
    ← LinearMap.range_eq_top, hj', comap_subtype_eq_top]

end

/-- On a class with fixed residue images, the remaining diagonal index
is the maximum precisely when a split member contains the whole of `H`. -/
theorem isGreatest_diagonalIndex_image_iff_of_map_mkQ_eq (U : Set (Submodule K M))
    (hs : ∀ S ∈ U, S ⊓ (P a ⊓ P b) = S ⊓ H)
    (hr : ∀ S ∈ U, ∀ i, i ≠ a → i ≠ b → S.map (P i).mkQ = H.map (P i).mkQ)
    [FiniteDimensional K (ker (F))]
    (hf : ∀ S ∈ U, FiniteDimensional K ((∀ i, S ⧸ (P i).comap S.subtype) ⧸
      LinearMap.range (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ))) :
    IsGreatest (diagonalIndex P '' U) (diagonalIndex Q H) ↔
      ∃ S ∈ U, H ≤ S ∧ S ⊓ P a ⊔ S ⊓ P b = S := by
  constructor
  · rintro ⟨⟨S, hS, he⟩, -⟩
    have := hf S hS
    exact ⟨S, hS, (diagonalIndex_eq_iff_of_map_mkQ_eq P S H hab (hs S hS) (hr S hS)).mp he⟩
  · rintro ⟨S, hS, h⟩
    have := hf S hS
    refine ⟨⟨S, hS,
      (diagonalIndex_eq_iff_of_map_mkQ_eq P S H hab (hs S hS) (hr S hS)).mpr h⟩, ?_⟩
    rintro _ ⟨V, hV, rfl⟩
    have := hf V hV
    rw [(finite_and_diagonalIndex_eq_sub_sub_of_map_mkQ_eq P V H hab (hs V hV) (hr V hV)).2]
    omega

end Submodule
