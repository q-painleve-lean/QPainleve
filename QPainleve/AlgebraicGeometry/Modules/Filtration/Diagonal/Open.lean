/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.FittingIdeal.Geometric
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Presentation

/-! # The open where the diagonal is epic at a prescribed cut -/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type*} [Fintype I]

namespace Filtration

variable {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}
    (ha : ∀ i, Antitone (P i))
    (hg : ∀ i n, isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))

namespace HasLocalDiagonalIndex

variable (h : HasLocalDiagonalIndex P d e) (c : I → ℤ)

local notation "Δ" => quotientDiagonal (fun i ↦ P i (c i))

/-- The open cut out by vanishing of the diagonal obstruction. Its
definition uses no common lower bound and makes no choice of presentations. -/
def epiLocus : Y.Opens :=
  letI := h.isFinitePresentation_cokernel ha hg c
  Hom.epiLocus Δ

/-- At any cut, the locus is computed by the ordinary simultaneous quotient map. -/
theorem epiLocus_def [(cokernel Δ).IsQuasicoherent] [(cokernel Δ).IsFiniteType] :
    h.epiLocus ha hg c = Hom.epiLocus Δ := by rfl

/-- An arbitrary test lands in this open exactly when the recomputed
diagonal is epic. -/
theorem epi_pulled_iff (g : T ⟶ Y) :
    Epi (quotientDiagonal (fun i ↦ pulled g (P i (c i)))) ↔
      Set.range g ⊆ h.epiLocus ha hg c := by
  have := h.isFinitePresentation_cokernel ha hg c
  rw [epiLocus_def, epi_quotientDiagonal_pulled_iff, Hom.epi_pullback_iff]

/-- A point belongs to the locus precisely when the diagonal on its residue fibre is epic. -/
theorem mem_epiLocus_iff (y : Y) :
    y ∈ h.epiLocus ha hg c ↔
      Epi (quotientDiagonal (fun i ↦ pulled (Y.fromSpecResidueField y) (P i (c i)))) := by
  have := h.isFinitePresentation_cokernel ha hg c
  rw [epiLocus_def, Hom.mem_epiLocus_iff, epi_quotientDiagonal_pulled_iff]

/-- The open is the whole base exactly when the diagonal at the cut is epic. -/
@[simp] theorem epiLocus_eq_top_iff : h.epiLocus ha hg c = ⊤ ↔ Epi Δ := by
  have := h.isFinitePresentation_cokernel ha hg c
  rw [epiLocus_def, Hom.epiLocus_eq_top_iff]

/-- The open pulls back to the open on the new base. It suffices that
the new filtration itself has the required grade ranks. -/
theorem epiLocus_baseChange (g : T ⟶ Y)
    (hg' : ∀ i n, isVectorBundleOfRank T (d i)
      (cokernel (ofLE _ _ (pulled_mono g (ha i (Int.le_add_one (le_refl n))))))) :
    (h.baseChange g).epiLocus (fun i ↦ (pulled_mono g).comp_antitone (ha i)) hg' c =
      g ⁻¹ᵁ h.epiLocus ha hg c := by
  have := h.isFinitePresentation_cokernel ha hg c
  have := (h.baseChange g).isFinitePresentation_cokernel
    (fun i ↦ (pulled_mono g).comp_antitone (ha i)) hg' c
  rw [epiLocus_def, epiLocus_def]
  exact Hom.epiLocus_eq_preimage Δ g _ (pulledDiagonalCokernelIso _ g)

include h ha hg in
/-- Surjectivity of the diagonal can be tested on geometric fibres.
The individual principal parts are allowed to have infinite rank. -/
theorem epi_iff_forall_geometric :
    Epi Δ ↔ ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
      Epi (quotientDiagonal (fun i ↦ pulled x (P i (c i)))) := by
  have := h.isFinitePresentation_cokernel ha hg c
  rw [Hom.epi_iff_forall_geometric]
  simp only [epi_quotientDiagonal_pulled_iff]

end HasLocalDiagonalIndex
end Filtration
end AlgebraicGeometry.Scheme.Modules
