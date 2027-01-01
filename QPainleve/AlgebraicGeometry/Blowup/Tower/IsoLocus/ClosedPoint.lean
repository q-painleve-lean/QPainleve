/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Centres.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

import QPainleve.AlgebraicGeometry.Blowup.Point.Fiber
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.AlgebraicGeometry.Morphisms.IsoLocus

/-!
# Isomorphism locus of a closed point blowup tower on a smooth surface

The projected centers are exactly the complement of the isomorphism locus
on a smooth surface over a perfect field.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsClosedPointTower

open QPainleve

/-- The centre of a closed point blowup tower on a smooth surface is exactly the set of
projected centers. -/
theorem centre_toBase_eq_range_baseCenter {k : Type u} [Field k] [PerfectField k]
    {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y} (hT : IsClosedPointTower X T)
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f] :
    T.toBase.centre = Set.range hT.baseCenter := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  rw [← hT.projectedCenterSupports_eq_range_baseCenter]
  induction hT with
  | nil =>
    rw [toBase_nil, (Scheme.Hom.centre_eq_empty_iff (𝟙 X)).mpr inferInstance,
      projectedCenterSupports_nil]
  | @snoc n W U I hU p hp hI ih =>
    let s := U.toBase ≫ f
    have : SmoothOfRelativeDimension 2 s := hU.smoothOfRelativeDimension f
    have : Smooth s := SmoothOfRelativeDimension.smooth 2 s
    have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian s
    have : IsRegular W := IsRegular.of_smooth s
    have : IsProper U.toBase := U.isProper_toBase
    obtain ⟨hsurj, hc⟩ : Surjective I.blowupToBase ∧ I.blowupToBase.centre = {p} :=
      hI ▸ s.surjective_and_centre_blowupToBase_of_closedPoint hp
    have hs : (I.support : Set W) = {p} := hI ▸ W.support_ker_fromSpecResidueField_of_isClosed hp
    rw [toBase_snoc, Scheme.Hom.centre_comp, ih, hc, projectedCenterSupports_snoc, hs]

end TauCeti.AlgebraicGeometry.BlowupTower.IsClosedPointTower
