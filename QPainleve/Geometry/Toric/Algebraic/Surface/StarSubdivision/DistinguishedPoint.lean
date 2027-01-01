/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Point
public import QPainleve.Geometry.Toric.Algebraic.Surface.StarSubdivision.Factorization

import QPainleve.Geometry.Toric.Algebraic.Cone.Coordinates
import QPainleve.Geometry.Toric.Algebraic.Cone.TwoDimensional
import QPainleve.Geometry.Toric.Algebraic.Surface.StarSubdivision.TwoDimensional
import QPainleve.Geometry.Toric.Algebraic.Surface.TwoDimensional

/-!
# Distinguished points in toric surface subdivisions

A star subdivision lifts each corner to a distinguished point of a
two-dimensional cone, including the node at the blowup center.
-/

public section

open AlgebraicGeometry CategoryTheory Module PointedCone

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i}

/-- The subdivision projection takes the distinguished point of a two-ray
regular cone to the distinguished point of the cone containing it. -/
@[reassoc]
theorem IsSubdivision.distinguishedSection_comp_schemeMap_of_le_of_card_toricRay_eq_two
    (h : Φ.IsSubdivision Ψ) (hΦ : Φ.IsRegular) (hN : finrank ℤ N = 2)
    {σ : Φ.cones} {τ : Ψ.cones} (hσ : Nat.card (ToricRay σ.val) = 2) (hle : σ.val ≤ τ.val) :
    Φ.distinguishedSection (R := R) σ ≫ h.toFanHom.schemeMap R =
      Ψ.distinguishedSection (R := R) τ :=
  h.distinguishedSection_comp_schemeMap_of_span_eq_top R
    (((isRegular_iff.mp hΦ) _ σ.property).span_eq_top_of_card_toricRay_eq_two Φ.lattice hN hσ) hle

/-- A two-ray star subdivision lifts every original corner to a corner in the
subdividing fan, including the corner at the center of the subdivision. -/
theorem IsTwoRayStarSubdivision.exists_lift_distinguishedSection
    (h : Φ.IsTwoRayStarSubdivision Ψ) (hN : finrank ℤ N = 2)
    (τ : Φ.cones) (hτ : Nat.card (ToricRay τ.val) = 2) :
    ∃ υ : Ψ.cones, Nat.card (ToricRay υ.val) = 2 ∧
      Ψ.distinguishedSection (R := R) υ ≫ h.isSubdivision.toFanHom.schemeMap R =
        Φ.distinguishedSection (R := R) τ := by
  cases h with
  | along hΦ σ hσ =>
    have hΨ := Φ.isRegular_starSubdivisionAlong hΦ σ.property
    have hex : ∃ υ : (Φ.starSubdivisionAlong hΦ σ.property).cones,
        Nat.card (ToricRay υ.val) = 2 ∧ υ.val ≤ τ.val := by
      by_cases hτσ : τ = σ
      · subst τ
        obtain ⟨e, b, hb⟩ := ((isRegular_iff.mp hΦ) _ σ.property).exists_basis_primitiveGenerators
          Φ.lattice hN hσ
        have hσshape := ((isRegular_iff.mp hΦ) _ σ.property).hull_eq_of_basis_primitiveGenerators
          Φ.lattice b e hb
        have hcone : σ.val = hull ℝ (Set.range (i ∘ b)) := by
          simpa only [Set.range_comp] using hσshape.symm
        obtain ⟨c, hc₀, hc₁, hc⟩ := Φ.exists_starSubdivisionAlong_basis hΦ σ.property b hcone 0
        refine ⟨⟨_, hc⟩, Φ.lattice.card_toricRay_hull_basis c, ?_⟩
        have h0 : c 0 = b 0 + b 1 := hc₀
        have h1 : c 1 = b 1 := hc₁
        change hull ℝ (Set.range (i ∘ c)) ≤ σ.val
        rw [hcone]
        simpa [Fin.range_fin_succ, Set.range_unique, Fin.tail, h0, h1] using
          (basisChart_le (i := i) b 1)
      · have hnot : ¬ σ.val ≤ τ.val := fun hle ↦
          hτσ (Φ.eq_of_le_fullCone hΦ hN hσ hle).symm
        exact ⟨⟨_, Φ.mem_starSubdivisionAlong_cones_of_not_le hΦ σ.property τ.property hnot⟩,
          hτ, le_rfl⟩
    obtain ⟨υ, hυ, hle⟩ := hex
    have hsub := (IsTwoRayStarSubdivision.along hΦ σ hσ).isSubdivision
    exact ⟨υ, hυ, hsub.distinguishedSection_comp_schemeMap_of_le_of_card_toricRay_eq_two
      R hΨ hN hυ hle⟩

end TauCeti.Toric.Fan
