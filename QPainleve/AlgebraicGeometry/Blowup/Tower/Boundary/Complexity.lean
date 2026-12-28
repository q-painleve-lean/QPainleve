/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Picard
public import QPainleve.AlgebraicGeometry.IdealSheaf.Boundary.Complexity

import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.BoundaryPrimes

/-!
# Boundary complexity under point blowups

When the projection of a closed-point blowup tower identifies two effective Cartier
boundaries, their complexity difference is the length of the tower.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsClosedPointTower

open QPainleve
open scoped Cardinal

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}
  (k : Type u) [Field k] [IsIntegral X] [IsNoetherian X]
  [X.Over (Spec (.of k))] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]

include k in
/-- Each new boundary prime offsets one of the exceptional Picard generators.
If the initial prime count plus the tower length exceeds the final count by `r`,
the complexity increases by `r`. -/
theorem exists_hasBoundaryComplexity_of_ncard (hT : IsClosedPointTower X T)
    {D : X.IdealSheafData} {B : Y.IdealSheafData} {r : ℕ}
    (hr : Module.rank ℤ (Additive (LineBundleClass X)) < ℵ₀)
    (hD : D.boundaryPrimes.Finite) (hB : B.boundaryPrimes.Finite)
    (h : B.boundaryPrimes.ncard + r = D.boundaryPrimes.ncard + n) :
    ∃ q, D.HasBoundaryComplexity q ∧ B.HasBoundaryComplexity (q + r) := by
  obtain ⟨q, hq⟩ := D.exists_hasBoundaryComplexity_iff.mpr ⟨hr, hD⟩
  refine ⟨q, hq, ?_⟩
  rw [hasBoundaryComplexity_iff, hq.eq, Module.finrank, Module.finrank,
    hT.rank_picard (X ↘ Spec (.of k)),
    Cardinal.toNat_add hr Cardinal.natCast_lt_aleph0, Cardinal.toNat_natCast]
  exact ⟨Cardinal.add_lt_aleph0 hr Cardinal.natCast_lt_aleph0, hB, by omega⟩

include k in
/-- A point blowup projection that identifies two effective Cartier boundaries
increases the boundary complexity by the number of blowups. In particular,
contracting an internal exceptional configuration of that size removes the
same amount of complexity. -/
theorem exists_hasBoundaryComplexity_of_subschemeIso
    (hr : Module.rank ℤ (Additive (LineBundleClass X)) < ℵ₀)
    (hT : IsClosedPointTower X T) {D : X.IdealSheafData} {B : Y.IdealSheafData}
    (hD : D.IsEffectiveCartier) (hB : B.IsEffectiveCartier)
    (e : B.subscheme ≅ D.subscheme)
    (he : e.hom ≫ D.subschemeι = B.subschemeι ≫ T.toBase) :
    ∃ q, D.HasBoundaryComplexity q ∧ B.HasBoundaryComplexity (q + n) := by
  have : IsNoetherian Y := T.isNoetherian
  have : IsIntegral Y := hT.isIntegral (X ↘ Spec (.of k))
  apply hT.exists_hasBoundaryComplexity_of_ncard k hr hD.finite_boundaryPrimes
    hB.finite_boundaryPrimes
  rw [(hB.bijOn_boundaryPrimes_of_subschemeIso hD T.toBase e he).ncard_eq]

end TauCeti.AlgebraicGeometry.BlowupTower.IsClosedPointTower
