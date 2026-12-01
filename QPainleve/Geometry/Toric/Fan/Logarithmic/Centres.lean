/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Logarithmic.Centres
public import QPainleve.Geometry.Toric.Fan.Boundary.SmoothPoint
public import QPainleve.Geometry.Toric.Fan.Smooth

import Mathlib.Analysis.Complex.Polynomial.Basic
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.Geometry.Toric.Fan.Boundary.Node
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# Projected centers of logarithmic toric resolutions

Each projected center of a point resolution of a toric surface with no zeros in the
pulled-back logarithmic form is on the toric boundary. At a node it is the distinguished
point of a unique two-ray cone. At a smooth boundary point its ideal is given by a
unique ray and binomial parameter. These are the two kinds of proper centers used in
Lutz's Sarkisov links in [the appendix to Hacking and Keating, Proposition 8.11][HKL].

[HKL]: https://arxiv.org/abs/2005.05010v3
-/

public section

open AlgebraicGeometry CategoryTheory Module TopologicalSpace
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} (b : Basis (Fin 2) ℤ N)

local notation "rankTwo" => (Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2))
local notation "X" => Φ.algebraicRealization
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "f" => Φ.algebraicRealizationStructureMap

/-- A projected center of a specified logarithmic point tower on a complete regular
toric surface is either a toric node or a smooth binomial center. The node determines
a unique two-ray cone, and the smooth center determines a unique ray and parameter.
The assertion concerns the reduced ideal on the original surface and allows projected
images of infinitely near centers. -/
theorem baseCenter_cases_of_totalTransform_le_ramification
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) {Y : Scheme} {n : ℕ}
    {T : QPainleve.BlowupTower X n Y} (hT : QPainleve.BlowupTower.IsClosedPointTower X T) :
    letI := hc.nonempty_cones
    letI : SmoothOfRelativeDimension 2 (X ↘ S) :=
      rankTwo ▸ Φ.smoothOfRelativeDimension_algebraicRealizationStructureMap hΦ
    let D := Φ.boundaryIdeal hc.nonempty_cones
    D.comap T.toBase ≤ hT.ramificationIdealSheafToBase ℂ →
    ∀ j : Fin n, let p := hT.baseCenter j
      (∃! σ : Φ.cones, Nat.card (ToricRay σ.val) = 2 ∧
        Φ.distinguishedPointHom σ (IsLocalRing.closedPoint ℂ) = p) ∨
      (¬ D.IsNodeOfReducedBoundary f p ∧
        ∃! a : Φ.Ray × ℂˣ, (a.1.internalCenter b a.2).val.map
          ((Φ.boundarySubschemeComplexIso hc.nonempty_cones).hom ≫ D.subschemeι) =
            (Scheme.fromSpecResidueField X p).ker) := by
  intro D h j p
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : SmoothOfRelativeDimension 2 (X ↘ S) :=
    rankTwo ▸ Φ.smoothOfRelativeDimension_algebraicRealizationStructureMap hΦ
  have hp : IsClosed ({p} : Set X) := hT.isClosed_baseCenter j
  have hD := (Φ.comap_toricBoundaryIdeal_finiteFanSchemeComplexIso_inv
      hc.nonempty_cones ▸
    (Φ.isEffectiveCartier_toricBoundaryIdeal ℂ hΦ).comap
      Φ.finiteFanSchemeComplexIso.inv)
  have hmem : p ∈ D.support :=
    hT.range_baseCenter_subset_support_of_totalTransform_le_ramification ℂ hD h ⟨j, rfl⟩
  by_cases hn : D.IsNodeOfReducedBoundary f p
  · apply Or.inl
    let eΦ := Φ.finiteFanSchemeComplexIso
    let x := eΦ.inv p
    have hx : eΦ.hom x = p := (Scheme.homeoOfIso eΦ).apply_symm_apply _
    let boundary := Φ.boundaryIdeal hc.nonempty_cones
    have hn' := (boundary.isNodeOfReducedBoundary_comap_iff_of_isOpenImmersion
      Φ.algebraicRealizationStructureMap eΦ.hom x).mpr (hx.symm ▸ hn)
    rw [Φ.comap_boundaryIdeal_finiteFanSchemeComplexIso hc.nonempty_cones,
      Φ.finiteFanSchemeComplexIso_hom_comp_algebraicRealizationStructureMap] at hn'
    have hcone := (Φ.isNodeOfReducedBoundary_iff_existsUnique_twoRayCone ℂ hΦ hc rankTwo).mp hn'
    have hpoint (σ : Φ.cones) :
        Φ.distinguishedSection (R := ℂ) σ (IsLocalRing.closedPoint ℂ) = x ↔
        Φ.distinguishedPointHom σ (IsLocalRing.closedPoint ℂ) = p := by
      have heval : eΦ.hom (Φ.distinguishedSection (R := ℂ) σ (IsLocalRing.closedPoint ℂ)) =
          Φ.distinguishedPointHom σ (IsLocalRing.closedPoint ℂ) := by
        change (Φ.distinguishedSection (R := ℂ) σ ≫ Φ.finiteFanSchemeComplexIso.hom)
          (IsLocalRing.closedPoint ℂ) = _
        rw [Φ.distinguishedSection_comp_finiteFanSchemeComplexIso_hom]
      exact eΦ.hom.isOpenEmbedding.injective.eq_iff.symm.trans (by
        rw [heval, hx])
    obtain ⟨σ, ⟨hσ, hσx⟩, huniq⟩ := hcone
    refine ⟨σ, ⟨hσ, (hpoint σ).mp hσx⟩, ?_⟩
    intro τ ⟨hτ, hτx⟩
    exact huniq τ ⟨hτ, (hpoint τ).mpr hτx⟩
  · refine Or.inr ⟨hn, ?_⟩
    rw [Φ.boundarySubschemeComplexIso_hom_subschemeι hc.nonempty_cones]
    exact Φ.existsUnique_internalCenter_of_mem_boundary_of_not_isNode_of_iso ℂ b hΦ hc
      Φ.finiteFanSchemeComplexIso
      Φ.finiteFanSchemeComplexIso_hom_comp_algebraicRealizationStructureMap D
      (Φ.comap_boundaryIdeal_finiteFanSchemeComplexIso _) hp hmem hn

end TauCeti.Toric.Fan
