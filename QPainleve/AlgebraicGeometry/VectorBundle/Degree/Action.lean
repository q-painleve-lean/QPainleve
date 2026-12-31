/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Degree

/-! # Degree of the action of a line bundle -/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

/-- Twisting changes degree by the degree of the line bundle times
the rank, without choosing a fixed-rank presentation. -/
theorem degree_actionObj (k : Type u) [Field k] {X : Scheme.{u}} [IrreducibleSpace X]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 1) (N : InvertibleSheaf X) (F : FiniteLocallyFreeSheaf X) :
    degree k (N ⊙ₗ F) = degree k F + F.rank (genericPoint X) * N.eulerDegree k := by
  have h := FixedRank.vectorBundleDegree_actionObj k hX N
    (F.toFixedRank (x := genericPoint X) rfl)
  rwa [← degree_obj, FixedRank.actionObj_obj, ← degree_obj, toFixedRank_obj] at h

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
