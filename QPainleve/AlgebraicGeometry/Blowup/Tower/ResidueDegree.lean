/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.ResidueDegree
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint

/-! # Residue degrees of centres over a field -/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower

/-- Each centre of a regular point tower over a locally finite type scheme
has finite residue field extension, hence nonzero residue degree. -/
theorem centreResidueDegree_ne_zero {X Y : Scheme.{u}} {n : ℕ}
    (k : Type u) [Field k] [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    {T : BlowupTower X n Y} (ht : IsRegularPointTower X T) (i : Fin n) :
    ht.centreResidueDegree k i ≠ 0 := by
  induction ht with
  | nil => exact Fin.elim0 i
  | @snoc n Y T ht p hp hreg hdim ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [centreResidueDegree_snoc_last k ht hp hreg hdim]
      have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
      exact (T.toBase ≫ X ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed hp
    · rw [centreResidueDegree_snoc_castSucc k ht hp hreg hdim j]
      exact ih j

end TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower
