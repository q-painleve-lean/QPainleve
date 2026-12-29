/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.VectorBundle.Degree

/-! # Additivity of Euler degree on proper schemes of dimension at most one -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open FiniteLocallyFreeSheaf.FixedRank

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

/-- Euler degree is additive under tensor product even on reducible and
nonreduced curves, by the rank-one case of the vector bundle twist formula. -/
theorem eulerDegree_mul_of_topologicalKrullDim_le_one (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (hd : topologicalKrullDim X ≤ 1) (a b : LineBundleClass X) :
    eulerDegree k (a * b) = eulerDegree k a + eulerDegree k b := by
  obtain ⟨P, rfl⟩ := mk_surjective a
  obtain ⟨Q, rfl⟩ := mk_surjective b
  have htens := vectorBundleDegree_twist k hd ((InvertibleSheaf.toFixedRankOne _).obj P) Q
  rw [Nat.cast_one, one_mul, vectorBundleDegree_toFixedRankOne_obj,
    vectorBundleDegree_eq_eulerDegree_toInvertible] at htens
  rw [← mk_tensorProduct, eulerDegree_mk, eulerDegree_mk, eulerDegree_mk]
  refine Eq.trans ?_ htens
  apply InvertibleSheaf.eulerDegree_congr
  rw [toInvertible_obj_obj,
    twist_obj_obj, InvertibleSheaf.toFixedRankOne_obj_obj,
    ObjectProperty.ιOfLE_obj_obj]
  exact P.tensorProductObjIso Q

end TauCeti.AlgebraicGeometry.LineBundleClass
