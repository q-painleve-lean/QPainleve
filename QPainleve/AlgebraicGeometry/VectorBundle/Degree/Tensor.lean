/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Degree

/-! # Degree of a tensor product on a proper curve -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

/-- Degree of a tensor product, with the two ranks evaluated at the generic point. -/
theorem degree_tensor (k : Type u) [Field k] {X : Scheme.{u}} [IrreducibleSpace X]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 1) (E F : FiniteLocallyFreeSheaf X) :
    degree k (E ⊗ F) =
      F.rank (genericPoint X) * degree k E + E.rank (genericPoint X) * degree k F := by
  have h := FixedRank.vectorBundleDegree_tensor k hX
    (E.toFixedRank (x := genericPoint X) rfl) (F.toFixedRank (x := genericPoint X) rfl)
  rw [← degree_obj, ← degree_obj, ← degree_obj, toFixedRank_obj, toFixedRank_obj] at h
  refine (degree_congr k (eqToIso ?_)).trans h
  rw [FixedRank.tensor_obj_obj, toFixedRank_obj, toFixedRank_obj]
  rfl

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
