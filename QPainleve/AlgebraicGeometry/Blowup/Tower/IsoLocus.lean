/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Centres
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

import QPainleve.AlgebraicGeometry.Blowup.Point.Fiber
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Blowup.Modification

/-!
# The isomorphism locus of a blowup tower

The tower projection is an isomorphism away from the images of the successive center
supports. For a closed point tower on a smooth surface over a perfect field, the projected
centers form exactly the complement of the isomorphism locus.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

universe u

namespace QPainleve.BlowupTower

/-- A blowup tower is an isomorphism away from its projected center supports. -/
theorem centre_toBase_subset_projectedCenterSupports {X Y : Scheme.{u}} {n : ℕ}
    (T : BlowupTower X n Y) : T.toBase.centre ⊆ T.projectedCenterSupports := by
  induction T with
  | nil => simp only [toBase_nil, projectedCenterSupports_nil,
      (Scheme.Hom.centre_eq_empty_iff (𝟙 X)).mpr inferInstance, Set.Subset.rfl]
  | snoc U I ih =>
    rw [toBase_snoc, projectedCenterSupports_snoc]
    exact (Scheme.Hom.centre_comp_subset I.blowupToBase U.toBase).trans
      (Set.union_subset_union ih (Set.image_mono I.centre_blowupToBase_subset))

/-- The restriction of a tower projection to an open disjoint from all projected center
supports is an isomorphism. -/
theorem isIso_morphismRestrict_of_disjoint_projectedCenterSupports {X Y : Scheme.{u}} {n : ℕ}
    (T : BlowupTower X n Y) (U : X.Opens) (hU : Disjoint (U : Set X) T.projectedCenterSupports) :
    IsIso (T.toBase ∣_ U) :=
  T.toBase.disjoint_centre_iff.mp (hU.mono_right T.centre_toBase_subset_projectedCenterSupports)

namespace IsClosedPointTower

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

end IsClosedPointTower

end QPainleve.BlowupTower
