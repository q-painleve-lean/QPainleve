/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Window.Rank
import QPainleve.AlgebraicGeometry.Scheme.GeometricPoint
import QPainleve.AlgebraicGeometry.Modules.Subobject.Sup
public import QPainleve.AlgebraicGeometry.Modules.FittingIdeal.FiberRank

/-! # The open representing the window condition at one cut

The positive and negative cases use the same Fitting open of the
obstruction. At index zero the window puts no condition on the cut,
even when the recomputed intersection jumps in dimension.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.HasLocalDiagonalIndex

variable {Y : Scheme.{u}} {M : Y.Modules} {I : Type*} [Fintype I]
    {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}
    (h : HasLocalDiagonalIndex P d e) (ha : ∀ i, Antitone (P i))
    (hg : ∀ i n, isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))
    (he : ∀ i, ⨆ n, P i n = ⊤) (c : I → ℤ)

local notation "χ" => e - ∑ i, c i * (d i : ℤ)
local notation "U" => fun i ↦ P i (c i)
local notation "Δ" => quotientDiagonal U

/-- The window open of a single cut. At index zero it is the entire base. -/
def windowLocus : Y.Opens :=
  letI := h.isFinitePresentation_cokernel ha hg c
  if χ = 0 then ⊤ else (cokernel (Δ)).fiberRankLELocus (-χ).toNat

/-- The window is unrestricted at index zero and otherwise bounded by the
Fitting ideal of the obstruction. -/
theorem windowLocus_def
    [(cokernel (Δ)).IsQuasicoherent] [(cokernel (Δ)).IsFiniteType] :
    h.windowLocus ha hg c =
      if χ = 0 then ⊤ else (cokernel (Δ)).fiberRankLELocus (-χ).toNat := by rfl

/-- Away from index zero the window open is the Fitting open of the
obstruction for the smallest possible fibre dimension. -/
theorem windowLocus_of_ne_zero (hc : χ ≠ 0)
    [(cokernel (Δ)).IsQuasicoherent] [(cokernel (Δ)).IsFiniteType] :
    h.windowLocus ha hg c = (cokernel (Δ)).fiberRankLELocus (-χ).toNat := by
  rw [windowLocus_def, ite_eq_right hc]

/-- At positive index the window open is the previously defined epic locus. -/
theorem windowLocus_eq_epiLocus (hc : 0 < χ) :
    h.windowLocus ha hg c = h.epiLocus ha hg c := by
  have := h.isFinitePresentation_cokernel ha hg c
  rw [h.windowLocus_of_ne_zero ha hg c hc.ne', Int.toNat_eq_zero.mpr (neg_nonpos.mpr hc.le),
    epiLocus_def, Hom.epiLocus_def, fiberRankLELocus_def]

/-- At the balanced cut the window never excludes points. -/
@[simp] theorem windowLocus_eq_top_of_eq_zero (hc : χ = 0) : h.windowLocus ha hg c = ⊤ := by
  unfold windowLocus
  rw [ite_eq_left hc]

/-- Window opens commute with base change as soon as the pulled grades
have the indicated ranks. -/
theorem windowLocus_baseChange {T : Scheme.{u}} (g : T ⟶ Y)
    (hg' : ∀ i n, isVectorBundleOfRank T (d i)
      (cokernel (ofLE _ _ (pulled_mono g (ha i (Int.le_add_one (le_refl n))))))) :
    (h.baseChange g).windowLocus (fun i ↦ (pulled_mono g).comp_antitone (ha i)) hg' c =
      g ⁻¹ᵁ h.windowLocus ha hg c := by
  have := h.isFinitePresentation_cokernel ha hg c
  have : (cokernel (quotientDiagonal (fun i ↦ pulled g (P i (c i))))).IsFinitePresentation :=
    (h.baseChange g).isFinitePresentation_cokernel
      (fun i ↦ (pulled_mono g).comp_antitone (ha i)) hg' c
  by_cases hc : χ = 0
  · rw [windowLocus_eq_top_of_eq_zero _ _ _ _ hc, h.windowLocus_eq_top_of_eq_zero ha hg c hc]
    simp
  · rw [windowLocus_of_ne_zero _ _ _ _ hc, h.windowLocus_of_ne_zero ha hg c hc]
    exact fiberRankLELocus_eq_preimage _ _ _ (pulledDiagonalCokernelIso U g)

include he

/-- A window holds on the base exactly when its open contains all points. -/
@[simp] theorem windowLocus_eq_top_iff :
    h.windowLocus ha hg c = ⊤ ↔ Window χ U := by
  rcases lt_trichotomy 0 (χ) with hp | hz | hn
  · rw [h.windowLocus_eq_epiLocus ha hg c hp, epiLocus_eq_top_iff,
      h.window_iff_epi ha hg he c hp]
  · rw [h.windowLocus_eq_top_of_eq_zero ha hg c hz.symm, ← hz]
    exact iff_of_true rfl (window_zero _)
  have hk : χ = -(((-χ).toNat : ℕ) : ℤ) := by omega
  have := h.isFinitePresentation_cokernel ha hg c
  rw [h.window_iff_isVectorBundleOfRank_cokernel ha hg he c hn.ne,
    h.isVectorBundleOfRank_cokernel_iff_geometric_iInf_eq_bot ha hg he c hk,
    h.windowLocus_of_ne_zero ha hg c hn.ne]
  rw [Scheme.Opens.eq_top_iff_forall_geometric]
  simp only [range_subset_fiberRankLELocus_iff,
    h.iInf_pulled_eq_bot_iff_rank_le ha hg he c hk]

/-- The window open represents the full condition on arbitrary test
schemes, with the filtration pulled back by taking images. -/
theorem window_pulled_iff {T : Scheme.{u}} (g : T ⟶ Y) :
    Window χ (fun i ↦ pulled g (P i (c i))) ↔ Set.range g ⊆ h.windowLocus ha hg c := by
  have hg' := fun i n ↦ grade_rank_pulled_of_grade_rank (r := fun _ ↦ d i)
    (ha i) (he i) g n (fun j _ ↦ hg i j)
  rw [← Scheme.Hom.preimage_eq_top_iff_range_subset, ← h.windowLocus_baseChange ha hg c g hg']
  exact ((h.baseChange g).windowLocus_eq_top_iff
    (fun i ↦ (pulled_mono g).comp_antitone (ha i)) hg'
    (fun i ↦ by rw [← pulled_iSup, he, pulled_top]) c).symm

/-- A point belongs to the window open precisely when its residue-field cut is a window. -/
theorem mem_windowLocus_iff (y : Y) :
    y ∈ h.windowLocus ha hg c ↔
      Window χ (fun i ↦ pulled (Y.fromSpecResidueField y) (P i (c i))) := by
  have hmem := (h.window_pulled_iff ha hg he c (Y.fromSpecResidueField y)).symm
  erw [Scheme.range_fromSpecResidueField, Set.singleton_subset_iff] at hmem
  exact hmem

end AlgebraicGeometry.Scheme.Modules.Filtration.HasLocalDiagonalIndex
