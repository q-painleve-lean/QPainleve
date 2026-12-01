/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import QPainleve.Geometry.Toric.BaseChange.Fan.Map
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Complex
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision

import QPainleve.AlgebraicGeometry.Blowup.Point.Projective
import QPainleve.AlgebraicGeometry.Blowup.Projective.Global
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.Geometry.Toric.BaseChange.FiniteType
import QPainleve.Geometry.Toric.BaseChange.FunctionField
import QPainleve.Geometry.Toric.BaseChange.ProjectiveSpace
import QPainleve.Geometry.Toric.Fan.CommonRefinement
import QPainleve.Geometry.Toric.Fan.StarSubdivision.Factorization
import QPainleve.Geometry.Toric.Fan.StarSubdivision.Global
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Projectivity of regular toric surfaces

A regular subdivision of a surface fan preserves and reflects projectivity
because its projection is an ordered tower of point blowups. Comparing with
the plane fan on a common regular subdivision gives projectivity for complete
regular surface fans.
-/

public section

open AlgebraicGeometry CategoryTheory Module
open TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V}
  {Φ Ψ : Fan i}

local notation "S" => Spec (CommRingCat.of k)

/-- A regular subdivision of a regular surface fan preserves and reflects
projectivity of its scheme over the coefficient field. -/
theorem IsSubdivision.isProjectiveOver_iff (h : Ψ.IsSubdivision Φ)
    (hΦ : Φ.IsRegular) (hΨ : Ψ.IsRegular) (hN : finrank ℤ N = 2) :
    (Ψ.finiteFanScheme k).IsProjectiveOver k ↔ (Φ.finiteFanScheme k).IsProjectiveOver k := by
  have hchain := h.exists_starSubdivision_factorization hΦ hΨ hN
  clear h hΨ
  induction hchain with
  | refl => exact Iff.rfl
  | @tail Δ Ψ hpre hstep ih =>
    obtain ⟨hΔ, σ, hc⟩ := hstep
    obtain ⟨h₀, e, -, he, -⟩ := Δ.exists_iso_blowup_starSubdivisionAlong k hΔ σ hN hc
    let H := Δ.starSubdivisionAlong_isSubdivision hΔ σ.property h₀
    let q := Δ.distinguishedSection (R := k) σ
    let I := q.ker
    let X := Δ.finiteFanScheme k
    let : I.blowup.Over S := ⟨I.blowupToBase ≫ (X ↘ S)⟩
    let : e.hom.IsOver S := ⟨by
      change e.hom ≫ I.blowupToBase ≫ Δ.finiteFanSchemeToSpec k =
        (Δ.starSubdivisionAlong hΔ σ.property).finiteFanSchemeToSpec k
      rw [← Category.assoc, he, H.toFanHom.finiteFanSchemeHom_comp_finiteFanSchemeToSpec k]⟩
    have hover : e.inv.IsOver S := inferInstance
    refine Iff.trans ⟨?_, ?_⟩ ih
    · intro hproj
      let := hproj
      have hB : I.blowup.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k e.inv
      let : Nonempty Δ.cones := ⟨σ⟩
      let : SmoothOfRelativeDimension 2 (X ↘ S) :=
        hN ▸ Δ.smoothOfRelativeDimension_finiteFanSchemeToSpec k hΔ
      let : Smooth (X ↘ S) := SmoothOfRelativeDimension.smooth 2 _
      let : IsNoetherian X := isNoetherian_of_finiteType (X ↘ S)
      let x : X := q (IsLocalRing.closedPoint k)
      have hr : Set.range q = {x} :=
        Set.range_eq_singleton fun y ↦ congrArg q (Subsingleton.elim y _)
      have hx : IsClosed ({x} : Set X) := hr ▸ q.isClosedEmbedding.isClosed_range
      have hi : I = (X.fromSpecResidueField x).ker := q.ker_eq_ker_fromSpecResidueField
      exact Scheme.IsProjectiveOver.of_pointBlowup x hx (hi ▸ hB)
    · intro hproj
      let : X.IsProjectiveOver k := hproj
      let : I.blowup.IsProjectiveOver k := I.isProjectiveOver_blowup_of_isNoetherianRing k
      exact Scheme.IsProjectiveOver.of_isClosedImmersion k e.hom

/-- The scheme of a complete regular rank-two fan is projective over the coefficient field. -/
theorem isProjectiveOver_finiteFanScheme_of_isComplete (Φ : Fan i)
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N) :
    (Φ.finiteFanScheme k).IsProjectiveOver k := by
  let plane := projectiveSpace b Φ.lattice
  have hplane := isRegular_projectiveSpace b Φ.lattice
  have hcplane := isComplete_projectiveSpace b Φ.lattice
  have hN := (finrank_eq_card_basis b).trans (Fintype.card_fin 2)
  obtain ⟨Ω, hΩΦ, hΩplane, hΩ⟩ :=
    (FanEquiv.refl plane).exists_common_regular_subdivision_of_complete hΦ hplane hc hcplane b
  have hp : (plane.finiteFanScheme k).IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k (finiteFanSchemeToProjectiveSpace k b Φ.lattice)
  exact (hΩΦ.isProjectiveOver_iff k hΦ hΩ hN).mp
    ((hΩplane.isProjectiveOver_iff k hplane hΩ hN).mpr hp)

end TauCeti.Toric.Fan

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V}

/-- The complex realization of a complete regular surface fan is projective over `ℂ`. -/
theorem isProjectiveOver_algebraicRealization_of_isComplete (Φ : Fan i)
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N) :
    Φ.algebraicRealization.IsProjectiveOver ℂ := by
  let : (Φ.finiteFanScheme ℂ).IsProjectiveOver ℂ :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete ℂ hΦ hc b
  let e := Φ.finiteFanSchemeComplexIso
  let : e.hom.IsOver (Spec (.of ℂ)) :=
    ⟨Φ.finiteFanSchemeComplexIso_hom_comp_algebraicRealizationStructureMap⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion ℂ e.inv

end TauCeti.Toric.Fan
