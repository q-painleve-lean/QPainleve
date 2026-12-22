/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Descent
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import QPainleve.AlgebraicGeometry.Blowup.Smooth
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Blowup.Cohomology
import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve

/-!
# Connected fibers of a point blowup

At a regular closed point of local dimension two, the exceptional fiber is integral.
Every other fiber of the blowup projection is a singleton.
-/

public section

open CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {p : X} [IsLocallyNoetherian X]
  [IsRegularLocalRing (X.presheaf.stalk p)]

local notation "Iₚ" =>
  vanishingIdeal (Closeds.mk (closure (Set.singleton p)) isClosed_closure)
local notation "πₚ" => blowupToBase Iₚ
local notation "Eₚ" => comap Iₚ πₚ

/-- Blowing up a regular closed point of local dimension two has connected fibers. -/
theorem isConnected_preimage_singleton_blowup_closed_point (hp : IsClosed ({p} : Set X))
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) (y : X) :
    _root_.IsConnected (πₚ ⁻¹' {y}) := by
  by_cases hy : y = p
  · subst y
    have : IsIntegral (Eₚ).subscheme := isIntegral_exceptional_blowup_closed_point hdim hp
    rw [← range_subschemeι_comap_pointBlowup hp, ← Set.image_univ]
    exact isConnected_univ.image _ (Eₚ).subschemeι.continuous.continuousOn
  · have : Surjective πₚ := surjective_blowupToBase_point hp hdim
    obtain ⟨x, hx⟩ := (πₚ).surjective y
    have hs : ((Iₚ).support : Set X) = {p} :=
      (coe_support_vanishingIdeal _).trans hp.closure_eq
    have hinj := (Iₚ).injOn_blowupToBase_compl_support
    rw [hs] at hinj
    have hsub : πₚ ⁻¹' {y} ⊆ πₚ ⁻¹' {p}ᶜ := Set.preimage_mono
      (Set.singleton_subset_iff.mpr hy)
    have h : (πₚ ⁻¹' {y}).Subsingleton := fun a ha b hb ↦
      hinj (hsub ha) (hsub hb)
        ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)
    rw [h.eq_singleton_of_mem hx]
    exact isConnected_singleton

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (s : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 2 s] {x : X}

include s

/-- The blowup at the residue-field ideal of a closed point of a smooth surface is
surjective and is an isomorphism precisely away from that point. -/
theorem surjective_and_centre_blowupToBase_of_closedPoint (hx : IsClosed ({x} : Set X)) :
    let π := (X.fromSpecResidueField x).ker.blowupToBase
    Surjective π ∧ π.centre = {x} := by
  obtain ⟨hs, hdim⟩ := (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq s 2).mp inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian s
  have := isRegularLocalRing_stalk_of_smooth s x
  have := IdealSheafData.isContraction_blowupToBase_ker_fromSpecResidueField hx (hdim x hx)
  exact ⟨inferInstance,
    IdealSheafData.centre_blowupToBase_ker_fromSpecResidueField hx (hdim x hx)⟩

/-- A blowup of a closed rational point of a smooth surface has that point as its
non-isomorphism locus. -/
theorem centre_eq_singleton_of_blowup_at_rational_point
    (p : Spec (.of k) ⟶ X) [IsClosedImmersion p]
    (e : Y ≅ p.ker.blowup) {f : Y ⟶ X} (he : e.hom ≫ p.ker.blowupToBase = f) :
    f.centre = {p (IsLocalRing.closedPoint k)} := by
  have hx : IsClosed ({p (IsLocalRing.closedPoint k)} : Set X) := by
    let o : Spec (.of k) := IsLocalRing.closedPoint k
    exact Set.image_singleton (f := ⇑p) (a := o) ▸ p.isClosedMap {o} isClosed_singleton
  rw [← he, Hom.centre_def, Hom.isoLocus_comp_of_isIso, ← Hom.centre_def,
    p.ker_eq_ker_fromSpecResidueField]
  exact (s.surjective_and_centre_blowupToBase_of_closedPoint hx).2

end AlgebraicGeometry.Scheme.Hom
