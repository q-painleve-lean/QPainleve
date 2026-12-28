/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Open
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Epic

/-! # The open cover by epic lower cuts and the obstruction at negative index -/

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

variable (h : HasLocalDiagonalIndex P d e)

/-- Raising the cut can only shrink the open where the diagonal is epic. -/
theorem antitone_epiLocus : Antitone (h.epiLocus ha hg) := by
  intro l c hl
  let U := h.epiLocus ha hg c
  have he := (h.epi_pulled_iff ha hg c U.ι).mpr (by simp [U])
  have he' := epi_quotientDiagonal_of_le
    (U := fun i ↦ pulled U.ι (P i (c i)))
    (V := fun i ↦ pulled U.ι (P i (l i))) (fun i ↦ pulled_mono U.ι (ha i (hl i)))
  have hs := (h.epi_pulled_iff ha hg l U.ι).mp he'
  rw [Scheme.Opens.range_ι] at hs
  exact hs

/-- The opens for the negative uniform cuts cover the base. There is
no hypothesis of a global lower bound. -/
theorem iSup_epiLocus_eq_top :
    ⨆ n : ℕ, h.epiLocus ha hg (fun _ ↦ -(n : ℤ)) = ⊤ := by
  refine top_le_iff.mp fun y _ ↦ ?_
  obtain ⟨n, _, hr, -⟩ :=
    hasDiagonalIndex_iff.mp (hasLocalDiagonalIndex_iff.mp h (Y.fromSpecResidueField y))
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨n, (h.mem_epiLocus_iff ha hg _ y).mpr hr.epi⟩

include h ha hg in
/-- On a nonempty scheme an epic cut has nonnegative expected index.
This also rules out artificial witnesses from truncating a negative integer. -/
theorem nonneg_of_epi [Nonempty Y] (c : I → ℤ)
    (hc : Epi (quotientDiagonal (fun i ↦ P i (c i)))) :
    0 ≤ e - ∑ i, c i * (d i : ℤ) := by
  have h' := hasDiagonalIndex_of_cut ha hg c (h.rank_of_epi ha hg c hc)
    (e := _ + ∑ i, c i * (d i : ℤ)) (add_sub_cancel_right _ _).symm
  have he := h.eq_of_forall_flat ha hg fun _ _ _ f _ ↦ h'.pullback f
  omega

/-- No geometric point has surjective diagonal at a cut of negative expected index. -/
theorem epiLocus_eq_bot_of_neg (c : I → ℤ) (hc : e - ∑ i, c i * (d i : ℤ) < 0) :
    h.epiLocus ha hg c = ⊥ := by
  let U := h.epiLocus ha hg c
  refine bot_unique fun y hy ↦ False.elim ?_
  have : Nonempty U.toScheme := ⟨⟨y, hy⟩⟩
  have he := (h.epi_pulled_iff ha hg c U.ι).mpr (by simp [U])
  exact hc.not_ge ((h.baseChange U.ι).nonneg_of_epi
    (fun i ↦ (pulled_mono U.ι).comp_antitone (ha i))
    (fun i n ↦ isVectorBundleOfRank_pulledCokernel U.ι
      (ha i (Int.le_add_one (le_refl n))) (by infer_instance) (hg i n)) c he)

end HasLocalDiagonalIndex
end Filtration
end AlgebraicGeometry.Scheme.Modules
