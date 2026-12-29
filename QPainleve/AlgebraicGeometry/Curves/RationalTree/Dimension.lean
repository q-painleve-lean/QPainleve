/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.RationalTree.Basic
import QPainleve.AlgebraicGeometry.IdealSheaf.Dimension
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic

/-! # Dimension of a rational tree -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- Every rational tree has topological dimension one. -/
theorem HasNonnegativeTreeDegree.topologicalKrullDim_subscheme
    {k : Type u} [Field k] [X.Over (Spec (.of k))] {L : InvertibleSheaf X}
    {I : X.IdealSheafData} {d : ℕ} (h : HasNonnegativeTreeDegree k L I d) :
    topologicalKrullDim I.subscheme = 1 := by
  induction h with
  | line e _ =>
    exact e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm.trans
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)
  | union _ _ hI hJ =>
    rw [topologicalKrullDim_subscheme_inf, hI, hJ, sup_idem]

end AlgebraicGeometry.Scheme.IdealSheafData
