/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Regular
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Fiber.BaseChange
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Intertwiner

/-! # Nonzero horizontal bundle maps on field-valued fibres of the projective line -/

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open TauCeti.AlgebraicGeometry.RationalDifferenceConnection

public section

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] {E F : FiniteLocallyFreeSheaf (projectiveLine R)}
    {K : Type u} [Field K] [Algebra R K]

local notation "G" => Scheme.Modules.pullback (baseChangeProjection R K)
local notation "L" => projectiveLine K
local notation "p" => PrimeSpectrum.comap (algebraMap R K) (⊥ : PrimeSpectrum K)
local notation "hdim" =>
  le_of_eq (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := L) K)

/-- Transfer the horizontal isomorphism test to the underlying bundle map
in arbitrary identifications of the two fibres. The source must have positive
degree, the degree must not increase, and the rank must not decrease. -/
theorem isIso_of_hasNonpositiveInvariantDegrees_of_fiberRank_le
    (hr : fiberRank E p ≤ fiberRank F p)
    (hd : 0 < fiberDegree E p) (hle : fiberDegree F p ≤ fiberDegree E p)
    {σ : L ≅ L} {C D : RationalDifferenceConnection σ}
    (i : C.bundle.obj ≅ (G).obj E.obj) (j : D.bundle.obj ≅ (G).obj F.obj)
    (hc : C.HasNonpositiveInvariantDegrees K hdim)
    (hf : D.HasNonpositiveInvariantDegrees K hdim)
    (g : (G).obj E.obj ⟶ (G).obj F.obj)
    (hg : g ≠ 0) (f : C ⟶ D) (hw : i.hom ≫ g = f.hom.hom.hom ≫ j.hom) :
    IsIso g := by
  have hn : f ≠ 0 := by
    rintro rfl
    apply hg
    apply (cancel_epi i.hom).mp
    rw [hw, Limits.comp_zero]
    change (0 : C.bundle.obj ⟶ D.bundle.obj) ≫ j.hom = 0
    simp
  let B := FiniteLocallyFreeSheaf.pullback (baseChangeProjection R K)
  have i' : C.bundle.obj ≅ (B.obj E).obj := by simpa only [B, pullback_obj_obj] using i
  have j' : D.bundle.obj ≅ (B.obj F).obj := by simpa only [B, pullback_obj_obj] using j
  rw [fiberRank_comap_bot E K (genericPoint L), fiberRank_comap_bot F K (genericPoint L),
    ← rank_eq_of_iso i', ← rank_eq_of_iso j'] at hr
  rw [fiberDegree_comap_bot E K, ← degree_congr K i'] at hd hle
  rw [fiberDegree_comap_bot F K, ← degree_congr K j'] at hle
  have := isIso_of_hasNonpositiveInvariantDegrees K hdim hc hf hr hd hle f hn
  have : IsIso f.hom.hom.hom := (forgetBundle σ ⋙
    ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree L)).map_isIso f
  exact IsIso.of_isIso_fac_left hw

end TauCeti.AlgebraicGeometry.projectiveLine
