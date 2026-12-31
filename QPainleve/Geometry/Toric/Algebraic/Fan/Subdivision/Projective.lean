/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Fan.Map

import TauCeti.Geometry.Toric.Algebraic.BaseChange.FieldFibres
import QPainleve.AlgebraicGeometry.Blowup.Tower.Projective
import QPainleve.Geometry.Toric.Algebraic.BaseChange.ProjectiveSpace
import QPainleve.Geometry.Toric.Algebraic.Fan.CommonRefinement
import QPainleve.Geometry.Toric.Algebraic.Fan.StarSubdivision.Tower.Basic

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
  obtain ⟨_, Y, T, e, hT, he, -⟩ := h.exists_toric_subdivision_blowup_tower_with k hΦ hΨ hN
    (Φ.finiteFanSchemeToSpec k) (fun {W} g _ ↦ IsIntegral W ∧ SmoothOfRelativeDimension 2 g) (by
      intro Δ H hΔ σ _ W f e he
      let : Nonempty Δ.cones := ⟨σ⟩
      let : Nonempty W := ⟨e.hom (Δ.distinguishedSection (R := k) σ (IsLocalRing.closedPoint k))⟩
      refine ⟨isIntegral_of_isOpenImmersion e.inv, ?_⟩
      have := (smoothOfRelativeDimension_isStableUnderBaseChange.{u} 2).respectsIso
      rw [← MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 2) e.hom,
        ← Category.assoc, he, H.toFanHom.finiteFanSchemeHom_comp_finiteFanSchemeToSpec k]
      exact hN ▸ hΔ.smoothOfRelativeDimension_finiteFanSchemeToSpec k)
  let : Y.Over S := ⟨T.toBase ≫ Φ.finiteFanSchemeToSpec k⟩
  let : e.hom.IsOver S := ⟨by
    change e.hom ≫ T.toBase ≫ Φ.finiteFanSchemeToSpec k = Ψ.finiteFanSchemeToSpec k
    rw [← Category.assoc, he, h.toFanHom.finiteFanSchemeHom_comp_finiteFanSchemeToSpec k]⟩
  have : e.inv.IsOver S := inferInstance
  constructor
  · intro hproj
    have hY : Y.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k e.inv
    exact hT.isProjectiveOver_base hY
  · intro hproj
    let : Y.IsProjectiveOver k := T.isProjectiveOver k (h := ⟨rfl⟩)
    exact Scheme.IsProjectiveOver.of_isClosedImmersion k e.hom

/-- The scheme of a complete regular rank-two fan is projective over the coefficient field. -/
theorem isProjectiveOver_finiteFanScheme_of_isComplete {V : Type*} [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} (Φ : Fan i)
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N) :
    (Φ.finiteFanScheme k).IsProjectiveOver k := by
  have hN : Module.finrank ℤ N = 2 := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)
  let j := (TensorProduct.mk ℤ ℝ N 1).toAddMonoidHom
  have hj : IsIntegralLattice j := isIntegralLattice_iff.mpr
    ⟨Φ.lattice.free, Φ.lattice.finite, LinearEquiv.refl _ _, fun _ ↦ rfl⟩
  let Γ := Φ.mapEquiv hj (AddEquiv.refl N)
  let g := Φ.mapEquivIso hj (AddEquiv.refl N)
  have hΓ : Γ.IsRegular := g.isRegular_iff.mpr hΦ
  have hcΓ : Γ.IsComplete := g.isComplete_iff.mpr hc
  suffices (Γ.finiteFanScheme k).IsProjectiveOver k by
    let e := g.finiteFanSchemeIso k
    have : e.hom.IsOver (Spec (.of k)) := by
      change (g.finiteFanSchemeIso k).hom.IsOver _
      rw [FanEquiv.finiteFanSchemeIso_hom]
      infer_instance
    exact Scheme.IsProjectiveOver.of_isClosedImmersion k e.hom
  let plane := projectiveSpace b Γ.lattice
  have hplane := isRegular_projectiveSpace b Γ.lattice
  have hcplane := isComplete_projectiveSpace b Γ.lattice
  obtain ⟨Ω, hΩΦ, hΩplane, hΩ⟩ :=
    (FanEquiv.refl plane).exists_common_regular_subdivision_of_complete hΓ hplane hcΓ hcplane b
  have hp : (plane.finiteFanScheme k).IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k (finiteFanSchemeToProjectiveSpace k b Γ.lattice)
  exact (hΩΦ.isProjectiveOver_iff k hΓ hΩ hN).mp
    ((hΩplane.isProjectiveOver_iff k hplane hΩ hN).mpr hp)

end TauCeti.Toric.Fan
