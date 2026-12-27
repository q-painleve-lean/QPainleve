/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring

/-! # From ruled generators to plane generators

A shear by the fiber changes the section square by an even number. In the
even case a single elementary transformation first changes the parity.
These operations work on integral classes with no effectivity hypotheses.
-/

public section

open Submodule

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M] {B : LinearMap.BilinForm ℤ M}
  {C f E δ : M} {k : ℤ}

private theorem normalize_section (hs : B.IsSymm)
    (hC : B C C = -k) (hf : B f f = 0) (hCf : B C f = 1)
    (hE : B E E = -1) (hCE : B C E = 0) (hfE : B f E = 0)
    (hdC : B δ C = 2 - k) (hdf : B δ f = 2) (hdE : B δ E = 1) :
    ∃ S D : M, B S S = -1 ∧ B S f = 1 ∧ B D D = -1 ∧ B S D = 0 ∧ B f D = 0 ∧
      B δ S = 1 ∧ B δ D = 1 ∧
      ∀ P : Submodule ℤ M, f ∈ P → (S ∈ P ∧ D ∈ P ↔ C ∈ P ∧ E ∈ P) := by
  have hfC := (hs.eq f C).trans hCf
  have hEC := (hs.eq E C).trans hCE
  have hEf := (hs.eq E f).trans hfE
  obtain ⟨t, ht⟩ : ∃ t : ℤ, k = 2 * t ∨ k = 2 * t + 1 := ⟨k / 2, by omega⟩
  rcases ht with rfl | rfl
  · refine ⟨C + t • f - E, f - E, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case refine_8 =>
      intro P h
      have ht := P.smul_mem t h
      rw [P.sub_mem_iff_right h]
      exact and_congr_left fun he ↦ by rw [P.sub_mem_iff_left he, P.add_mem_iff_left ht]
    all_goals simp_all [map_add, map_sub, map_smul]
    all_goals ring
  · refine ⟨C + t • f, E, ?_, ?_, hE, ?_, hfE, ?_, hdE, ?_⟩
    · simp [map_add, map_smul, hC, hf, hCf, hfC]; ring
    · simp [map_add, map_smul, hCf, hf]
    · simp [map_add, map_smul, hCE, hfE]
    · simp [map_add, map_smul, hdC, hdf]; ring
    intro P h
    rw [P.add_mem_iff_left (P.smul_mem t h)]

/-- A ruled triple containing one exceptional class admits a plane triple
with the same integral span and degrees three, one and one. The equivalence
of containment in arbitrary submodules also preserves orthogonality to
any further classes. -/
theorem IsSymm.exists_plane_triple (hs : B.IsSymm)
    (hC : B C C = -k) (hf : B f f = 0) (hCf : B C f = 1)
    (hE : B E E = -1) (hCE : B C E = 0) (hfE : B f E = 0)
    (hdC : B δ C = 2 - k) (hdf : B δ f = 2) (hdE : B δ E = 1) :
    ∃ H S D : M, B H H = 1 ∧ B S S = -1 ∧ B D D = -1 ∧
      B H S = 0 ∧ B H D = 0 ∧ B S D = 0 ∧ B δ H = 3 ∧ B δ S = 1 ∧ B δ D = 1 ∧
      ∀ P : Submodule ℤ M, H ∈ P ∧ S ∈ P ∧ D ∈ P ↔ C ∈ P ∧ f ∈ P ∧ E ∈ P := by
  obtain ⟨S, D, hS, hSf, hD, hSD, hfD, hdS, hdD, hmem⟩ :=
    normalize_section hs hC hf hCf hE hCE hfE hdC hdf hdE
  have hfS := (hs.eq f S).trans hSf
  refine ⟨S + f, S, D, ?_, hS, hD, ?_, ?_, hSD, ?_, hdS, hdD, ?_⟩
  · simp [map_add, hS, hSf, hfS, hf]
  · simp [map_add, hS, hfS]
  · simp [map_add, hSD, hfD]
  · simp [map_add, hdS, hdf]
  intro P
  constructor
  · rintro ⟨h, hs, hd⟩
    have hf := (P.add_mem_iff_right hs).mp h
    obtain ⟨hc, he⟩ := (hmem P hf).mp ⟨hs, hd⟩
    exact ⟨hc, hf, he⟩
  · rintro ⟨hc, hf, he⟩
    obtain ⟨hs, hd⟩ := (hmem P hf).mpr ⟨hc, he⟩
    exact ⟨P.add_mem hs hf, hs, hd⟩

/-- Convert a ruled generating family to a plane generating family while
retaining all exceptional classes other than the one used in the triple.
The two new exceptional indices are `none` and `some none`. -/
theorem IsSymm.exists_plane_generators_of_ruled {ι : Type*} [DecidableEq ι] (hs : B.IsSymm)
    {F : ι → M} (hgen : span ℤ (insert C (insert f (insert E (Set.range F)))) = ⊤)
    (hC : B C C = -k) (hf : B f f = 0) (hCf : B C f = 1)
    (hE : B E E = -1) (hCE : B C E = 0) (hfE : B f E = 0)
    (hdC : B δ C = 2 - k) (hdf : B δ f = 2) (hdE : B δ E = 1)
    (hF : ∀ i j, B (F i) (F j) = if i = j then -1 else 0)
    (ho : ∀ i, B (F i) C = 0 ∧ B (F i) f = 0 ∧ B (F i) E = 0)
    (hdF : ∀ i, B δ (F i) = 1) :
    ∃ (H : M) (G : Option (Option ι) → M), span ℤ (insert H (Set.range G)) = ⊤ ∧
      B H H = 1 ∧ (∀ i, B H (G i) = 0) ∧
      (∀ i j, B (G i) (G j) = if i = j then -1 else 0) ∧
      B δ H = 3 ∧ (∀ i, B δ (G i) = 1) ∧ ∀ i, G (some (some i)) = F i := by
  obtain ⟨H, S, D, hH, hS, hD, hHS, hHD, hSD, hdH, hdS, hdD, hmem⟩ :=
    hs.exists_plane_triple hC hf hCf hE hCE hfE hdC hdf hdE
  let G : Option (Option ι) → M := fun o ↦ o.elim S (fun x ↦ x.elim D F)
  have horth (i : ι) : B (F i) H = 0 ∧ B (F i) S = 0 ∧ B (F i) D = 0 :=
    (hmem (ker (B (F i)))).mpr (ho i)
  refine ⟨H, G, ?_, hH, ?_, ?_, hdH, ?_, fun _ ↦ rfl⟩
  · let P := span ℤ (insert H (Set.range G))
    have hg (i) : G i ∈ P := subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))
    obtain ⟨hc, hf, he⟩ := (hmem P).mp
      ⟨subset_span (Set.mem_insert _ _), hg none, hg (some none)⟩
    apply top_unique
    rw [← hgen]
    apply span_le.mpr
    simp only [Set.insert_subset_iff, Set.range_subset_iff]
    exact ⟨hc, hf, he, fun i ↦ hg (some (some i))⟩
  · rintro (_ | (_ | i))
    · exact hHS
    · exact hHD
    · exact (hs.eq _ _).trans (horth i).1
  · rintro (_ | (_ | i)) (_ | (_ | j))
    all_goals simp [G, hS, hD, hSD, (hs.eq D S).trans hSD, hF,
      fun i ↦ (horth i).2.1, fun i ↦ (horth i).2.2,
      fun i ↦ (hs.eq S (F i)).trans (horth i).2.1,
      fun i ↦ (hs.eq D (F i)).trans (horth i).2.2]
  · rintro (_ | (_ | i))
    · exact hdS
    · exact hdD
    · exact hdF i

end LinearMap.BilinForm
