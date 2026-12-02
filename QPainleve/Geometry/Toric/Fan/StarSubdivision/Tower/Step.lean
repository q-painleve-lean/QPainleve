/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Basic
public import QPainleve.Geometry.Toric.BaseChange.Boundary.Node
public import QPainleve.Geometry.Toric.Fan.StarSubdivision.Boundary

/-!
# Comparisons for a toric nodal blowup step

Nodality is preserved across a model of a subdivision. The comparison for
the next star subdivision respects both the projection and the exceptional class.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData QPainleve.BlowupTower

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

/-- Appending a star-subdivision blowup extends the comparison over the base and the
ordered ray markings. Earlier markings pull back along the new fan map, and the final
marking comes from the newly inserted ray. -/
theorem IsSubdivision.toric_blowup_tower_snoc (H : Ψ.IsSubdivision Φ)
    (hΨ : Ψ.IsRegular) (σ : Ψ.cones) (hσ : Nat.card (ToricRay σ.val) = 2)
    {n : ℕ} {Y : Scheme} (T : QPainleve.BlowupTower (Φ.finiteFanScheme k) n Y)
    (I : Y.IdealSheafData) (e : Ψ.finiteFanScheme k ≅ Y)
    (he : e.hom ≫ T.toBase = H.toFanHom.finiteFanSchemeHom k) :
    let Ω := Ψ.starSubdivisionAlong hΨ σ.property
    let h₀ := ne_bot_of_card_toricRay_eq_two hσ
    let F := Ψ.starSubdivisionAlong_isSubdivision hΨ σ.property h₀
    let marks (Λ : Fan i) {m : ℕ} {Z : Scheme}
        (U : QPainleve.BlowupTower (Φ.finiteFanScheme k) m Z) (f : Λ.finiteFanScheme k ⟶ Z) :=
      ∀ j : Fin m, ∃ (Δ : Fan i) (hΔ : Δ.IsRegular) (τ : Δ.cones)
        (hτ : Nat.card (ToricRay τ.val) = 2),
        let Γ := Δ.starSubdivisionAlong hΔ τ.property
        let hΓ := Δ.isRegular_starSubdivisionAlong hΔ τ.property
        let ρ := Δ.starSubdivisionAlongRay hΔ τ.property (ne_bot_of_card_toricRay_eq_two hτ)
        ∃ (_ : Δ.IsSubdivision Φ) (G : Λ.IsSubdivision Γ),
          LineBundleClass.pullback f (U.exceptionalClass j) =
            LineBundleClass.pullback (G.toFanHom.finiteFanSchemeHom k)
              (LineBundleClass.mk (Γ.isEffectiveCartier_rayDivisorIdeal k hΓ ρ).toInvertibleSheaf)⁻¹
    ∀ (g : Ω.finiteFanScheme k ≅ I.blowup)
      (_ : g.hom ≫ I.blowupToBase = F.toFanHom.finiteFanSchemeHom k ≫ e.hom)
      (_ : LineBundleClass.pullback g.hom I.blowupExceptionalClass =
        (LineBundleClass.mk
          (Ω.isEffectiveCartier_rayDivisorIdeal k (Ψ.isRegular_starSubdivisionAlong hΨ σ.property)
            (Ψ.starSubdivisionAlongRay hΨ σ.property h₀)).toInvertibleSheaf)⁻¹),
      marks Ψ T e.hom →
      g.hom ≫ (T.snoc I).toBase = (F.trans H).toFanHom.finiteFanSchemeHom k ∧
        marks Ω (T.snoc I) g.hom := by
  intro Ω h₀ F marks g hg hlast hclasses
  have hmarks := T.exceptionalClass_snoc_pullback I e.hom g.hom _ hg
  refine ⟨?_, fun j ↦ Fin.lastCases ?_ (fun j ↦ ?_) j⟩
  · rw [toBase_snoc, ← Category.assoc, hg, Category.assoc, he,
      ← FanHom.finiteFanSchemeHom_comp, ← IsSubdivision.toFanHom_trans F H]
  · refine ⟨Ψ, hΨ, σ, hσ, H, IsSubdivision.refl _, ?_⟩
    simpa only [IsSubdivision.toFanHom_refl, FanHom.finiteFanSchemeHom_id,
      LineBundleClass.pullback_id, Fin.snoc_last, hlast] using congrFun hmarks (Fin.last n)
  · obtain ⟨Δ, hΔ, τ, hτ, hΔΦ, G, hclass⟩ := hclasses j
    refine ⟨Δ, hΔ, τ, hτ, hΔΦ, F.trans G, ?_⟩
    have hj := congrFun hmarks j.castSucc
    simp only [Fin.snoc_castSucc] at hj
    rwa [hclass, LineBundleClass.pullback_comp, ← FanHom.finiteFanSchemeHom_comp,
      ← IsSubdivision.toFanHom_trans F G] at hj

end TauCeti.Toric.Fan
