/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus

import QPainleve.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Blowup.Modification

/-!
# Isomorphism locus off the projected supports of a blowup tower

The projection of an arbitrary blowup tower restricts to an isomorphism on any
open avoiding the projected supports of all its centers.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

open QPainleve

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

/-- A morphism missing the projected centers lands in the isomorphism locus
of the tower. -/
theorem range_subset_isoLocus_toBase {X Y U : Scheme.{u}} {n : ℕ}
    (T : BlowupTower X n Y) (j : U ⟶ X)
    (hj : Disjoint (Set.range j) T.projectedCenterSupports) :
    Set.range j ⊆ T.toBase.isoLocus := by
  intro x hx
  exact T.toBase.mem_isoLocus_iff_notMem_centre.mpr fun hc ↦
    Set.disjoint_left.mp hj hx (T.centre_toBase_subset_projectedCenterSupports hc)

/-- The restriction of a tower projection to an open disjoint from all projected center
supports is an isomorphism. -/
theorem isIso_morphismRestrict_of_disjoint_projectedCenterSupports {X Y : Scheme.{u}} {n : ℕ}
    (T : BlowupTower X n Y) (U : X.Opens) (hU : Disjoint (U : Set X) T.projectedCenterSupports) :
    IsIso (T.toBase ∣_ U) :=
  T.toBase.disjoint_centre_iff.mp (hU.mono_right T.centre_toBase_subset_projectedCenterSupports)

end TauCeti.AlgebraicGeometry.BlowupTower
