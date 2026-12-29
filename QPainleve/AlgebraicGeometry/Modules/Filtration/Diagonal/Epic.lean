/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Obstruction
import QPainleve.AlgebraicGeometry.VectorBundle.Zero

/-! # The expected kernel rank at epic cuts -/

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
  refine ⟨hc, ?_⟩
  simpa using h.rank_of_cokernel ha hg c
    (isVectorBundleOfRank_of_isZero (isZero_cokernel_of_epi _))

/-- Local witnesses suffice on an arbitrary base. The formula applies
to each epic cut, irrespective of how low the local witnesses are. -/
theorem HasLocalDiagonalIndex.rank_of_epi (h : HasLocalDiagonalIndex P d e)
    (c : I → ℤ) (hc : Epi (quotientDiagonal (fun i ↦ P i (c i)))) :
    HasDiagonalRank (fun i ↦ P i (c i)) (e - ∑ i, c i * (d i : ℤ)).toNat := by
  refine ⟨hc, ?_⟩
  simpa using h.rank_of_cokernel ha hg c
    (isVectorBundleOfRank_of_isZero (isZero_cokernel_of_epi _))

end Filtration
end AlgebraicGeometry.Scheme.Modules
