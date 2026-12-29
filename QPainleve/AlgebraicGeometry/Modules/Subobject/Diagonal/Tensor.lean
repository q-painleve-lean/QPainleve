/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Rank
public import QPainleve.AlgebraicGeometry.VectorBundle.Tensor

/-! # Tensoring a diagonal presentation with a line -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits hiding pullback
open CategoryTheory.Subobject hiding pullback
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} (L : InvertibleSheaf Y) {M : Y.Modules}

variable {I : Type*} [Finite I] (U : I → Subobject M)

local notation "R" => tensorRight L.obj

/-- At every cut, simultaneous lifting for the twisted steps is equivalent
to simultaneous lifting for the original steps. -/
theorem epi_quotientDiagonal_tensor_line_iff :
    Epi (quotientDiagonal (fun i ↦ imageSubobject ((R).map (U i).arrow))) ↔
      Epi (quotientDiagonal U) := by
  rw [← (R).epi_map_quotientDiagonal_iff U]
  exact (R).epi_map_iff_epi _

/-- The diagonal presentation retains the same rank for the recomputed
intersection and the same surjectivity condition. -/
theorem hasDiagonalRank_tensor_line_iff {r : ℕ} :
    HasDiagonalRank (fun i ↦ imageSubobject ((R).map (U i).arrow)) r ↔
      HasDiagonalRank U r := by
  rw [hasDiagonalRank_iff, hasDiagonalRank_iff, epi_quotientDiagonal_tensor_line_iff,
    ← (R).imageSubobject_map_iInf_arrow U, imageSubobject_mono]
  refine and_congr_right' ?_
  have e := Subobject.underlyingIso ((R).map (⨅ i, U i).arrow)
  exact ((isVectorBundleOfRank Y r).prop_iff_of_iso e).trans
    (isVectorBundleOfRank_tensor_line_iff L)

end AlgebraicGeometry.Scheme.Modules
