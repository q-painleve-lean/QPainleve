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

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}
  (k : Type u) [Field k] [IsIntegral X] [IsNoetherian X]

/-- Each new boundary prime offsets one of the exceptional Picard generators.
When the final prime count plus `r` equals the initial count plus the tower length,
translation by `r` identifies the complexity predicates, including their domains. -/
theorem hasBoundaryComplexity_iff_of_encard {k : Type u} [Field k]
    (hT : IsClosedPointTower X T) (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f]
    {D : X.IdealSheafData} {B : Y.IdealSheafData} {r : ℕ}
    (h : B.boundaryPrimes.encard + r = D.boundaryPrimes.encard + n) (q : ℤ) :
    B.HasBoundaryComplexity (q + r) ↔ D.HasBoundaryComplexity q := by
  have hf := congrArg (· < ⊤) h
  simp only [ENat.add_lt_top, ENat.natCast_lt_top, and_true] at hf
  simp only [hasBoundaryComplexity_iff, ← Set.encard_lt_top_iff, hf, Set.ncard_def,
    Module.finrank, hT.rank_picard f, Cardinal.add_lt_aleph0_iff, Cardinal.natCast_lt_aleph0,
    and_true]
  refine and_congr_right fun hr ↦ and_congr_right fun hn ↦ ?_
  have hcount := congrArg ENat.toNat h
  rw [ENat.toNat_add (hf.mpr hn).ne (ENat.natCast_ne_top r),
    ENat.toNat_add hn.ne (ENat.natCast_ne_top n), ENat.toNat_natCast, ENat.toNat_natCast] at hcount
  rw [Cardinal.toNat_add hr Cardinal.natCast_lt_aleph0, Cardinal.toNat_natCast]
  omega

variable [X.Over (Spec (.of k))] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]

include k in
/-- A point blowup projection that identifies two effective Cartier boundaries
increases the boundary complexity by the number of blowups. In particular,
contracting an internal exceptional configuration of that size removes the
same amount of complexity. -/
theorem hasBoundaryComplexity_iff_of_subschemeIso
    (hT : IsClosedPointTower X T) {D : X.IdealSheafData} {B : Y.IdealSheafData}
    (hD : D.IsEffectiveCartier) (hB : B.IsEffectiveCartier)
    (e : B.subscheme ≅ D.subscheme)
    (he : e.hom ≫ D.subschemeι = B.subschemeι ≫ T.toBase) :
    ∀ q, B.HasBoundaryComplexity (q + n) ↔ D.HasBoundaryComplexity q := by
  have : IsNoetherian Y := T.isNoetherian
  apply hT.hasBoundaryComplexity_iff_of_encard (X ↘ Spec (.of k))
  rw [Set.encard_congr (hB.bijOn_boundaryPrimes_of_subschemeIso hD T.toBase e he).equiv]

end TauCeti.AlgebraicGeometry.BlowupTower.IsClosedPointTower
