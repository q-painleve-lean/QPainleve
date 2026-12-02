/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Boundary.Ideal
public import QPainleve.Geometry.Toric.Fan.StarSubdivision.Boundary

import QPainleve.Geometry.Toric.BaseChange.Point.Blowup.Complex

/-!
# Star subdivisions of complex toric surfaces

Blowing up the distinguished point of a two-ray cone gives the complex realization
of the star subdivision. The inserted ray cuts out the exceptional divisor.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- The complex realization of a regular rank-two fan after star subdivision at a two-ray
cone is the blowup of its distinguished point. The blowup projection is the subdivision
map, and the pullback of the center ideal is the ideal of the inserted ray. -/
theorem exists_iso_blowup_distinguishedPointHom_starSubdivisionAlong
    (hΦ : Φ.IsRegular) (σ : Φ.cones) (hN : Module.finrank ℤ N = 2)
    (hc : Nat.card (ToricRay σ.val) = 2) :
    let Ψ := Φ.starSubdivisionAlong hΦ σ.property
    let J := (Φ.distinguishedPointHom σ).ker
    ∃ (h₀ : σ.val ≠ ⊥) (e : Ψ.algebraicRealization ≅ J.blowup),
      let H := Φ.starSubdivisionAlong_isSubdivision hΦ σ.property h₀
      e.hom ≫ J.blowupToBase = H.toFanHom.algebraicMap ∧
        J.comap H.toFanHom.algebraicMap = Ψ.rayBoundaryIdeal
          (Φ.isRegular_starSubdivisionAlong hΦ σ.property)
          (Φ.starSubdivisionAlongRay hΦ σ.property h₀) := by
  intro Ψ J
  obtain ⟨h₀, g, -, hg, -⟩ := Φ.exists_iso_blowup_starSubdivisionAlong ℂ hΦ σ hN hc
  let H := Φ.starSubdivisionAlong_isSubdivision hΦ σ.property h₀
  obtain ⟨e, he⟩ := H.toFanHom.exists_iso_blowup_distinguishedPointHom σ g hg
  exact ⟨h₀, e, he, H.toFanHom.comap_ker_distinguishedPointHom_eq_rayBoundaryIdeal σ _ _
    (Φ.comap_ker_distinguishedSection_eq_rayDivisorIdeal ℂ hΦ σ h₀ hN hc g hg)⟩

end TauCeti.Toric.Fan
