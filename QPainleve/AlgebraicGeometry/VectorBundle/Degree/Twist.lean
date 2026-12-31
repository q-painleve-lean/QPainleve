/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Degree

/-! # Degree of a twist by a line bundle -/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IrreducibleSpace X] (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 1) (N : InvertibleSheaf X)

include hX in
/-- Twisting changes the degree by rank times the degree of the line
bundle, with rank taken at the generic point. -/
theorem degree_actionObj (E : FiniteLocallyFreeSheaf X) :
    degree k (N ⊙ₗ E) = degree k E + E.rank (genericPoint X) * N.eulerDegree k := by
  let A := E.toFixedRank (x := genericPoint X) rfl
  have h := FixedRank.vectorBundleDegree_actionObj k hX N A
  rw [← degree_obj, FixedRank.actionObj_obj, ← degree_obj, toFixedRank_obj] at h
  exact h

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
