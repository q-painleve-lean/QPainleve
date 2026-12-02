/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.Boundary.Node
public import QPainleve.Geometry.Toric.Fan.StarSubdivision.Boundary

/-!
# Comparisons for a toric nodal blowup step

Nodality is preserved across a model of a subdivision. The comparison for
the next star subdivision respects both the projection and the exceptional class.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i}

/-- The reduced boundary on a model over a subdivision has a node exactly where the
subdividing fan has a boundary node. -/
theorem IsSubdivision.isNodeOfReducedBoundary_iff_of_iso (h : Ψ.IsSubdivision Φ)
    (hΦ : Nonempty Φ.cones) (hΨ : Nonempty Ψ.cones) {Y : Scheme}
    (f : Y ⟶ Φ.finiteFanScheme k) (e : Ψ.finiteFanScheme k ≅ Y)
    (he : e.hom ≫ f = h.toFanHom.finiteFanSchemeHom k) (x : Ψ.finiteFanScheme k) :
    (Ψ.toricBoundaryIdeal k hΨ).IsNodeOfReducedBoundary (Ψ.finiteFanSchemeToSpec k) x ↔
      ((Φ.toricBoundaryIdeal k hΦ).comap f).IsNodeOfReducedBoundary
        (f ≫ Φ.finiteFanSchemeToSpec k) (e.hom x) := by
  let D := (Φ.toricBoundaryIdeal k hΦ).comap f
  have hD : (D.comap e.hom).radical = Ψ.toricBoundaryIdeal k hΨ := by
    rw [radical_comap_of_isOpenImmersion]
    exact h.radical_comap_toricBoundaryIdeal_of_iso k hΨ hΦ f e he
  have hs : e.hom ≫ f ≫ Φ.finiteFanSchemeToSpec k = Ψ.finiteFanSchemeToSpec k := by
    rw [← Category.assoc, he, h.toFanHom.finiteFanSchemeHom_comp_finiteFanSchemeToSpec k]
  rw [← hD, isNodeOfReducedBoundary_radical, ← hs]
  exact D.isNodeOfReducedBoundary_comap_iff_of_isOpenImmersion _ e.hom x

/-- Blowing up a transported distinguished center gives the star subdivision,
with the new ray divisor identifying the exceptional class. -/
theorem exists_iso_blowup_starSubdivisionAlong_of_comap_eq
    (hΦ : Φ.IsRegular) (σ : Φ.cones) (hN : Module.finrank ℤ N = 2)
    (hσ : Nat.card (ToricRay σ.val) = 2) {Y : Scheme}
    (e : Φ.finiteFanScheme k ≅ Y) (I : Y.IdealSheafData)
    (hI : I.comap e.hom = (Φ.distinguishedSection (R := k) σ).ker) :
    let Ω := Φ.starSubdivisionAlong hΦ σ.property
    let hΩ := Φ.isRegular_starSubdivisionAlong hΦ σ.property
    let h₀ := ne_bot_of_card_toricRay_eq_two hσ
    let F := Φ.starSubdivisionAlong_isSubdivision hΦ σ.property h₀
    let ρ := Φ.starSubdivisionAlongRay hΦ σ.property h₀
    ∃ g : Ω.finiteFanScheme k ≅ I.blowup,
      g.hom ≫ I.blowupToBase = F.toFanHom.finiteFanSchemeHom k ≫ e.hom ∧
      LineBundleClass.pullback g.hom I.blowupExceptionalClass =
        (LineBundleClass.mk (Ω.isEffectiveCartier_rayDivisorIdeal k hΩ ρ).toInvertibleSheaf)⁻¹ := by
  obtain ⟨_, d, _, hd, _⟩ := exists_iso_blowup_starSubdivisionAlong k hΦ σ hN hσ
  refine ⟨d ≪≫ blowupIso e hI.symm, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, blowupIso_hom_blowupToBase, ← Category.assoc, hd]
  · rw [Iso.trans_hom, ← LineBundleClass.pullback_comp,
      I.pullback_blowupExceptionalClass e hI]
    exact pullback_blowupExceptionalClass_starSubdivisionAlong k hΦ σ _ hN hσ d hd

end TauCeti.Toric.Fan
