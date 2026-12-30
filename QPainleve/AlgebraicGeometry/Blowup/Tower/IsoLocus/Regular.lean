/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.RegularPoint
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import QPainleve.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Blowup.Modification

/-! # Regularity along the centre of a tower of point blowups -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower

open AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}

/-- The base of a tower of blowups at regular closed points is regular at each point
of the centre of the composite. Each new centre outside the previous one maps through
an isomorphism of local rings. -/
theorem isRegularLocalRing_stalk_of_mem_centre (hT : IsRegularPointTower X T)
    {x : X} (hx : x ∈ T.toBase.centre) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  induction hT with
  | nil =>
    rw [toBase_nil, (Scheme.Hom.centre_eq_empty_iff _).mpr inferInstance] at hx
    contradiction
  | @snoc n Y T _ p hp hreg hdim ih =>
    rw [toBase_snoc] at hx
    by_cases h : x ∈ T.toBase.centre
    · exact ih h
    obtain ⟨q, hq, rfl⟩ := ((Scheme.Hom.centre_comp_subset _ _) hx).resolve_left h
    have hq' := centre_blowupToBase_subset hq
    have he : q = p := by
      simpa only [coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk,
        hp.closure_eq, Set.mem_singleton_iff] using hq'
    subst q
    exact (isRegularLocalRing_stalk_iff_of_isIso_morphismRestrict T.toBase T.toBase.isoLocus
      (T.toBase.mem_isoLocus_iff_notMem_centre.mpr h)).mp hreg

end TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower
