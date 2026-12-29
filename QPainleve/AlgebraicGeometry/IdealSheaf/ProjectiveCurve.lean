/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Projectivity

/-! # Projectivity of integral closed curves -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- An integral closed subscheme of dimension at most one in a proper scheme
over a field is projective over that field. -/
theorem isProjectiveOver_subscheme_of_topologicalKrullDim_le_one
    {Y : Scheme.{u}} (k : Type u) [Field k]
    [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    (I : Y.IdealSheafData) [IsIntegral I.subscheme] (hd : topologicalKrullDim I.subscheme ≤ 1) :
    I.subscheme.IsProjectiveOver k := by
  have := I.subschemeι.isProper_over (Spec (.of k))
  exact Scheme.isProjectiveOver_of_topologicalKrullDim_le_one (k := k) hd

end AlgebraicGeometry.Scheme.IdealSheafData
