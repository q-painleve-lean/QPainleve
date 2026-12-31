/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Point.Basic

import QPainleve.Geometry.Toric.Algebraic.Cone.TwoDimensional

/-!
# Distinguished sections under fan subdivision

Under a subdivision of fans, the distinguished section of a two-ray cone maps along the induced
morphism of toric schemes to the distinguished section of the containing cone in the target fan.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.Toric.Fan

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i}

/-- The subdivision projection takes the distinguished point of a two-ray
regular cone to the distinguished point of the cone containing it. -/
@[reassoc]
theorem IsSubdivision.distinguishedSection_comp_schemeMap_of_le_of_card_toricRay_eq_two
    (h : Φ.IsSubdivision Ψ) (hΦ : Φ.IsRegular) (hN : Module.finrank ℤ N = 2)
    {σ : Φ.cones} {τ : Ψ.cones} (hσ : Nat.card (ToricRay σ.val) = 2) (hle : σ.val ≤ τ.val) :
    Φ.distinguishedSection (R := R) σ ≫ h.toFanHom.schemeMap R =
      Ψ.distinguishedSection (R := R) τ := by
  have hspan := ((isRegular_iff.mp hΦ) _ σ.property).span_eq_top_of_card_toricRay_eq_two
    Φ.lattice hN hσ
  apply h.toFanHom.distinguishedSection_comp_schemeMap_of_span_eq R σ τ
  · rw [h.toFanHom_realMap, LinearMap.id_coe]
    exact fun _ hx ↦ hle hx
  · rw [h.toFanHom_realMap, LinearMap.id_coe, Set.image_id, hspan]
    exact (top_unique (hspan ▸ Submodule.span_mono hle)).symm

end TauCeti.Toric.Fan
