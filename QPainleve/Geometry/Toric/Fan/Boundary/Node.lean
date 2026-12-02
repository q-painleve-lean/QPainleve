/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.Boundary.Node
public import QPainleve.Geometry.Toric.Fan.Boundary.Basic
public import QPainleve.Geometry.Toric.Fan.Point.Basic

/-!
# Nodes in complex toric surface boundaries

The comparison with the coefficient-field realization identifies nodality and
the distinguished points of the two-ray cones.
-/

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- The reduced boundary of the complex realization of a complete regular surface fan is nodal. -/
theorem atWorstNodalOfRelativeDimensionOne_boundaryIdeal (hΦ : Φ.IsRegular)
    (hc : Φ.IsComplete) (hdim : Module.finrank ℤ N = 2) :
    AtWorstNodalOfRelativeDimensionOne
      ((Φ.boundaryIdeal hc.nonempty_cones).subschemeι ≫ Φ.algebraicRealizationStructureMap) := by
  apply ((Φ.boundaryIdeal hc.nonempty_cones).atWorstNodalOfRelativeDimensionOne_comap_iff_of_isIso
    Φ.algebraicRealizationStructureMap Φ.finiteFanSchemeComplexIso.hom).mp
  rw [Φ.comap_boundaryIdeal_finiteFanSchemeComplexIso hc.nonempty_cones,
    Φ.finiteFanSchemeComplexIso_hom_comp_algebraicRealizationStructureMap]
  let := hc.nonempty_cones
  exact Φ.atWorstNodalOfRelativeDimensionOne_toricBoundary ℂ hΦ hc hdim

private theorem isNodeOfReducedBoundary_complexIso_iff (h₀ : Nonempty Φ.cones)
    (x : Φ.finiteFanScheme ℂ) :
    (Φ.toricBoundaryIdeal ℂ h₀).IsNodeOfReducedBoundary (Φ.finiteFanSchemeToSpec ℂ) x ↔
      (Φ.boundaryIdeal h₀).IsNodeOfReducedBoundary Φ.algebraicRealizationStructureMap
        (Φ.finiteFanSchemeComplexIso.hom x) := by
  simpa only [Φ.comap_boundaryIdeal_finiteFanSchemeComplexIso h₀,
    Φ.finiteFanSchemeComplexIso_hom_comp_algebraicRealizationStructureMap] using
    (Φ.boundaryIdeal h₀).isNodeOfReducedBoundary_comap_iff_of_isOpenImmersion
      Φ.algebraicRealizationStructureMap Φ.finiteFanSchemeComplexIso.hom x

private theorem finiteFanSchemeComplexIso_hom_distinguishedSection (σ : Φ.cones) :
    Φ.finiteFanSchemeComplexIso.hom
        (Φ.distinguishedSection (R := ℂ) σ (IsLocalRing.closedPoint ℂ)) =
      Φ.distinguishedPointHom σ (IsLocalRing.closedPoint ℂ) := by
  change (Φ.distinguishedSection (R := ℂ) σ ≫ Φ.finiteFanSchemeComplexIso.hom)
    (IsLocalRing.closedPoint ℂ) = _
  rw [Φ.distinguishedSection_comp_finiteFanSchemeComplexIso_hom]

/-- The distinguished point of a two-ray cone is a node of the complex boundary. -/
theorem isNodeOfReducedBoundary_distinguishedPoint (hΦ : Φ.IsRegular)
    (σ : Φ.cones) (hdim : Module.finrank ℤ N = 2) (hσ : Nat.card (ToricRay σ.val) = 2) :
    (Φ.boundaryIdeal ⟨σ⟩).IsNodeOfReducedBoundary Φ.algebraicRealizationStructureMap
      (Φ.distinguishedPointHom σ (IsLocalRing.closedPoint ℂ)) := by
  rw [← finiteFanSchemeComplexIso_hom_distinguishedSection σ,
    ← isNodeOfReducedBoundary_complexIso_iff ⟨σ⟩]
  exact Φ.isNodeOfReducedBoundary_distinguishedSection ℂ hΦ σ hdim hσ

/-- The nodes of the complex boundary are the distinguished points of unique two-ray cones. -/
theorem isNodeOfReducedBoundary_boundaryIdeal_iff_existsUnique_twoRayCone
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (hdim : Module.finrank ℤ N = 2)
    {z : Φ.algebraicRealization} :
    (Φ.boundaryIdeal hc.nonempty_cones).IsNodeOfReducedBoundary
      Φ.algebraicRealizationStructureMap z ↔
      ∃! σ : Φ.cones, Nat.card (ToricRay σ.val) = 2 ∧
        Φ.distinguishedPointHom σ (IsLocalRing.closedPoint ℂ) = z := by
  let e := Φ.finiteFanSchemeComplexIso
  have hz : e.hom (e.inv z) = z := (Scheme.homeoOfIso e).apply_symm_apply z
  have hn := isNodeOfReducedBoundary_complexIso_iff hc.nonempty_cones (e.inv z)
  rw [show Φ.finiteFanSchemeComplexIso.hom (e.inv z) = z from hz] at hn
  let := hc.nonempty_cones
  have hcone := Φ.isNodeOfReducedBoundary_iff_existsUnique_twoRayCone ℂ hΦ hc hdim (x := e.inv z)
  refine hn.symm.trans (hcone.trans ?_)
  refine existsUnique_congr fun σ ↦ and_congr_right fun _ ↦ ?_
  refine e.hom.isOpenEmbedding.injective.eq_iff.symm.trans ?_
  rw [show e.hom (Φ.distinguishedSection (R := ℂ) σ (IsLocalRing.closedPoint ℂ)) =
    Φ.distinguishedPointHom σ (IsLocalRing.closedPoint ℂ) from
    finiteFanSchemeComplexIso_hom_distinguishedSection σ, hz]

end TauCeti.Toric.Fan
