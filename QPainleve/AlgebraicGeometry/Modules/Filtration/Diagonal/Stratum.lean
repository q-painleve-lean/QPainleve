/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Universal.Rank
public import QPainleve.AlgebraicGeometry.VectorBundle.Rank.Stratum

/-! # The locally closed strata of universal intersections -/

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

/-- The locally closed stratum with prescribed obstruction rank. The
intersection rank is obtained by adding the signed index to this rank. -/
def obstructionStratum (k : ℕ) : Subobject Y :=
  letI := h.isFinitePresentation_cokernel ha hg c
  (cokernel (Δ)).rankStratum (fun V ↦ finite_sections_of_isAffineOpen _ V.val V.property) k

/-- The scheme structure is the rank stratum of the diagonal cokernel. -/
theorem obstructionStratum_def (k : ℕ)
    [(cokernel (Δ)).IsQuasicoherent] [(cokernel (Δ)).IsFiniteType] :
    h.obstructionStratum ha hg c k = (cokernel (Δ)).rankStratum
      (fun V ↦ finite_sections_of_isAffineOpen _ V.val V.property) k := by rfl

/-- The zero stratum is the open where the diagonal has zero obstruction. -/
theorem obstructionStratum_zero
    [(cokernel (Δ)).IsQuasicoherent] [(cokernel (Δ)).IsFiniteType] :
    h.obstructionStratum ha hg c 0 = Subobject.mk ((cokernel (Δ)).fiberRankLELocus 0).ι := by
  rw [obstructionStratum_def, rankStratum_zero]

/-- Membership tests the obstruction recomputed on the residue-field fibre. -/
theorem mem_range_obstructionStratum_iff (k : ℕ) (y : Y) :
    y ∈ Set.range (h.obstructionStratum ha hg c k).arrow ↔
      isVectorBundleOfRank (Spec (Y.residueField y)) k
        (cokernel (quotientDiagonal (fun i ↦ pulled (Y.fromSpecResidueField y) (P i (c i))))) := by
  have := h.isFinitePresentation_cokernel ha hg c
  rw [obstructionStratum_def, mem_range_rankStratum_iff]
  exact (isVectorBundleOfRank _ k).prop_iff_of_iso
    (pulledDiagonalCokernelIso U (Y.fromSpecResidueField y))

instance isImmersion_obstructionStratum (k : ℕ) :
    IsImmersion (h.obstructionStratum ha hg c k).arrow := by
  have := h.isFinitePresentation_cokernel ha hg c
  unfold obstructionStratum
  infer_instance

/-- On any base change the obstruction is recomputed from the pulled steps. -/
@[simp] theorem obstructionStratum_factors_iff (k : ℕ) {T : Scheme.{u}} (g : T ⟶ Y) :
    (h.obstructionStratum ha hg c k).Factors g ↔
      isVectorBundleOfRank T k (cokernel (quotientDiagonal (fun i ↦ pulled g (P i (c i))))) := by
  unfold obstructionStratum
  rw [rankStratum_factors_iff]
  exact (isVectorBundleOfRank T k).prop_iff_of_iso (pulledDiagonalCokernelIso U g)

/-- The locally closed obstruction strata commute with arbitrary pullback.
No exhaustiveness hypothesis is needed if the pulled grade ranks are given. -/
theorem obstructionStratum_baseChange (k : ℕ) {T : Scheme.{u}} (g : T ⟶ Y)
    (hg' : ∀ i n, isVectorBundleOfRank T (d i)
      (cokernel (ofLE _ _ (pulled_mono g (ha i (Int.le_add_one (le_refl n))))))) :
    (h.baseChange g).obstructionStratum (fun i ↦ (pulled_mono g).comp_antitone (ha i)) hg' c k =
      (Subobject.pullback g).obj (h.obstructionStratum ha hg c k) := by
  have := h.isFinitePresentation_cokernel ha hg c
  have : (cokernel (quotientDiagonal (fun i ↦ pulled g (P i (c i))))).IsFinitePresentation :=
    (h.baseChange g).isFinitePresentation_cokernel
      (fun i ↦ (pulled_mono g).comp_antitone (ha i)) hg' c
  unfold obstructionStratum
  rw [← rankStratum_pullback]
  exact (rankStratum_congr _ _ _ (pulledDiagonalCokernelIso U g) k).symm

include he

/-- The stratum represents universal intersections of the corresponding
rank on all test schemes, including the excess-rank cases. -/
theorem obstructionStratum_factors_iff_universal_iInf_rank {n k : ℕ}
    (hnk : (n : ℤ) - k = χ) {T : Scheme.{u}} (g : T ⟶ Y) :
    (h.obstructionStratum ha hg c k).Factors g ↔
      PreservesIntersection (fun i ↦ pulled g (P i (c i))) ∧
        isVectorBundleOfRank T n (⨅ i, pulled g (P i (c i)) : Subobject _) := by
  rw [obstructionStratum_factors_iff]
  obtain ⟨ha', hg', he'⟩ := pulled_filtration_of_grade_rank ha hg he g
  exact (h.baseChange g).isVectorBundleOfRank_cokernel_iff_universal_iInf_rank ha' hg' he' c hnk

include h ha hg in
/-- At a balanced cut the open zero stratum represents universal vanishing. -/
theorem zeroStratum_factors_iff_of_index_zero (hc : χ = 0)
    [(cokernel (Δ)).IsQuasicoherent] [(cokernel (Δ)).IsFiniteType]
    {T : Scheme.{u}} (g : T ⟶ Y) :
    (Subobject.mk ((cokernel (Δ)).fiberRankLELocus 0).ι).Factors g ↔
      PreservesIntersection (fun i ↦ pulled g (P i (c i))) ∧
        (⨅ i, pulled g (P i (c i))) = ⊥ := by
  rw [← h.obstructionStratum_zero ha hg c, eq_bot_iff_isVectorBundleOfRank_zero]
  exact h.obstructionStratum_factors_iff_universal_iInf_rank ha hg he c (by omega) g

end AlgebraicGeometry.Scheme.Modules.Filtration.HasLocalDiagonalIndex
