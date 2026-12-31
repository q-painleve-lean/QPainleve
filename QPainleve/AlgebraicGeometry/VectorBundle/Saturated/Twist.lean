/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Saturated.Tensor
public import TauCeti.AlgebraicGeometry.VectorBundle.Degree

/-! # Degree of the saturation after twisting -/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 1) (N : InvertibleSheaf X)

variable [IsLocallyNoetherian X] [IsNormalScheme X] {E : FiniteLocallyFreeSheaf X}
    (L : Submodule X.functionField ((genericFiber X).obj E).obj)

/-- The saturation of the transported generic image has the degree
of the original saturation plus the twist correction. -/
theorem degree_saturatedSubbundle_range_actionHomRight :
    degree k ((N ⊙ₗ E).saturatedSubbundle
      (LinearMap.range ((genericFiber X).map (N ⊴ₗ E.saturatedSubbundleι L hX)).hom.hom) hX) =
      degree k (E.saturatedSubbundle L hX) +
        Module.finrank X.functionField L * N.eulerDegree k := by
  let e : (N ⊙ₗ E.saturatedSubbundle L hX).obj ≅
      ((N ⊙ₗ E).saturatedSubbundle
        (LinearMap.range ((genericFiber X).map (N ⊴ₗ
          E.saturatedSubbundleι L hX)).hom.hom) hX).obj :=
    whiskerLeftSaturatedIso hX L ((InvertibleSheaf.toFiniteLocallyFree X).obj N)
  let A := (E.saturatedSubbundle L hX).toFixedRank (x := genericPoint X) rfl
  have h := FixedRank.vectorBundleDegree_actionObj k hX N A
  rw [← degree_obj, FixedRank.actionObj_obj, ← degree_obj, toFixedRank_obj,
    rank_saturatedSubbundle] at h
  rw [← degree_congr k e]
  exact h

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
