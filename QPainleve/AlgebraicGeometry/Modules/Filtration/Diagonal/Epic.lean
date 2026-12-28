/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Local
import QPainleve.Algebra.BigOperators.Finset.Int
import QPainleve.AlgebraicGeometry.VectorBundle.Zero

/-! # The expected kernel rank at every epic cut -/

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

include ha hg

/-- Raising the cut subtracts the ranks of the intervening grades
provided that the new diagonal is still epic. -/
theorem HasDiagonalIndex.rank_of_epi (h : HasDiagonalIndex P d e)
    (c : I → ℤ) (hc : Epi (quotientDiagonal (fun i ↦ P i (c i)))) :
    HasDiagonalRank (fun i ↦ P i (c i)) (e - ∑ i, c i * (d i : ℤ)).toNat := by
  obtain ⟨n, hn⟩ := h.exists_lower ha hg
  let l := c ⊓ fun _ ↦ -(n : ℤ)
  have hl : l ≤ c := inf_le_left
  obtain ⟨r, hr, he⟩ := hn l inf_le_right
  have H := hr.of_ge (U := fun i ↦ P i (c i)) (fun i ↦ ha i (hl i)) hc
    (fun i ↦ interval_rank (ha i) (d i) (fun j _ ↦ hg i j) (hl i))
  rw [← Finset.interval_index d hl] at he
  convert H using 1
  omega

/-- Local witnesses suffice on an arbitrary base. The formula applies
to each epic cut, irrespective of how low the local witnesses are. -/
theorem HasLocalDiagonalIndex.rank_of_epi (h : HasLocalDiagonalIndex P d e)
    (c : I → ℤ) (hc : Epi (quotientDiagonal (fun i ↦ P i (c i)))) :
    HasDiagonalRank (fun i ↦ P i (c i)) (e - ∑ i, c i * (d i : ℤ)).toNat := by
  refine (hasDiagonalRank_iff_forall_openCover Y.affineCover).mpr fun j ↦ ?_
  have hp := epi_quotientDiagonal_pulled (fun i ↦ P i (c i)) (Y.affineCover.f j)
  cases isEmpty_or_nonempty (Y.affineCover.X j) with
  | inl he => exact ⟨hp, isVectorBundleOfRank_of_isEmpty⟩
  | inr hne =>
    let f := Y.affineCover.f j
    exact (hasLocalDiagonalIndex_iff.mp h f).rank_of_epi
      (fun i ↦ (pulled_mono f).comp_antitone (ha i))
      (fun i n ↦ isVectorBundleOfRank_pulledCokernel f
        (ha i (Int.le_add_one (le_refl n))) (by infer_instance) (hg i n)) c hp

end Filtration
end AlgebraicGeometry.Scheme.Modules
