/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.Basic
public import TauCeti.AlgebraicGeometry.Curves.Projectivity

/-! # Projectivity of integral curves on a blowup tower -/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

/-- An integral closed subscheme of dimension at most one on a blowup
tower over a proper base is projective over the ground field. -/
theorem isProjectiveOver_subscheme {X Y : Scheme.{u}} {n : ℕ} (T : BlowupTower X n Y)
    (k : Type u) [Field k] [Y.Over (Spec (.of k))] [X.Over (Spec (.of k))]
    [T.toBase.IsOver (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (I : Y.IdealSheafData) [IsIntegral I.subscheme] (hd : topologicalKrullDim I.subscheme ≤ 1) :
    I.subscheme.IsProjectiveOver k := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsProper (Y ↘ Spec (.of k)) := by
    rw [← comp_over T.toBase (Spec (.of k))]
    infer_instance
  have : IsProper (I.subscheme ↘ Spec (.of k)) := by
    rw [I.over_eq_subschemeι_comp]
    infer_instance
  exact Scheme.isProjectiveOver_of_topologicalKrullDim_le_one (k := k) hd

end TauCeti.AlgebraicGeometry.BlowupTower
