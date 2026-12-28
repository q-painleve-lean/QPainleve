/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Nodal.Basic
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Picard
public import QPainleve.AlgebraicGeometry.IdealSheaf.Boundary.Complexity

import QPainleve.AlgebraicGeometry.Blowup.Point.BoundaryPrimes
import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Complexity

/-!
# Boundary complexity under nodal blowups

For a surface with a boundary divisor, the complexity is its Picard rank plus two
minus the number of boundary prime divisors. Blowing up a node adds one exceptional
coordinate to the Picard group and one prime to the reduced total boundary. This is
the corner blowup invariance of the charge in Friedman's
*On the geometry of anticanonical pairs*, Lemmas 1.2 and 2.2.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsNodalBoundaryTower

open QPainleve

open Scheme.IdealSheafData

variable {k : Type u} [Field k] [PerfectField k] {X Y : Scheme.{u}} [IsNoetherian X]
  (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f]
  {D : X.IdealSheafData} {n : ℕ} {T : BlowupTower X n Y}

/-- A nodal boundary tower adds one prime to the total boundary at each blowup. -/
theorem encard_boundaryPrimes_comap (hT : IsNodalBoundaryTower D f (𝟙 X) T) :
    (D.comap T.toBase).boundaryPrimes.encard = D.boundaryPrimes.encard + n := by
  induction hT with
  | nil => simp
  | @snoc m W R I hR p hp hI hnode ih =>
    subst I
    have := R.isNoetherian
    have := hR.isClosedPointTower.smoothOfRelativeDimension f
    have hDp : p ∈ (D.comap R.toBase).support := by
      simpa only [Category.comp_id] using mem_support_of_isNodeOfReducedBoundary hnode
    rw [toBase_snoc, comap_comp,
      encard_boundaryPrimes_comap_pointBlowup _ (R.toBase ≫ f) hp hDp, ih]
    push_cast
    rw [add_assoc]

/-- A nodal tower preserves the domain and value of complexity. Both the Picard
rank and the number of boundary primes increase by the length of the tower. -/
theorem hasBoundaryComplexity_comap {f : X ⟶ Spec (.of k)} [SmoothOfRelativeDimension 2 f]
    [IsIntegral X]
    (hT : IsNodalBoundaryTower D f (𝟙 X) T) :
    (D.comap T.toBase).HasBoundaryComplexity = D.HasBoundaryComplexity := by
  ext q
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have : IsRegular X := IsRegular.of_smooth f
  simpa using (hT.isClosedPointTower.isRegularPointTower f).hasBoundaryComplexity_iff_of_encard
    (D := D) (B := D.comap T.toBase) (r := 0) (by simpa using hT.encard_boundaryPrimes_comap f) q

end TauCeti.AlgebraicGeometry.BlowupTower.IsNodalBoundaryTower
