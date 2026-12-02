/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Basic
public import QPainleve.Geometry.Toric.BaseChange.Boundary.Basic
public import QPainleve.Geometry.Toric.Fan.StarSubdivision.TwoDimensional

/-!
# Comparisons for a toric nodal blowup step

Appending a star subdivision extends the comparison over the base and identifies
the ordered exceptional classes with pullbacks of ray divisor classes.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData QPainleve.BlowupTower

namespace TauCeti.Toric.Fan

universe u

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i}

/-- The exceptional classes of the tower, pulled back to the subdividing fan scheme,
are the total pullbacks of new ray divisor classes from the corresponding star subdivisions. -/
abbrev HasToricExceptionalClasses (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (Φ Λ : Fan i) {n : ℕ} {Y : Scheme}
    (T : QPainleve.BlowupTower (Φ.finiteFanScheme R) n Y) (f : Λ.finiteFanScheme R ⟶ Y) : Prop :=
  ∀ j : Fin n, ∃ (Δ : Fan i) (hΔ : Δ.IsRegular) (σ : Δ.cones)
    (hσ : Nat.card (ToricRay σ.val) = 2),
    let Ω := Δ.starSubdivisionAlong hΔ σ.property
    let hΩ := Δ.isRegular_starSubdivisionAlong hΔ σ.property
    let ρ := Δ.starSubdivisionAlongRay hΔ σ.property (ne_bot_of_card_toricRay_eq_two hσ)
    ∃ (_ : Δ.IsSubdivision Φ) (G : Λ.IsSubdivision Ω),
      LineBundleClass.pullback f (T.exceptionalClass j) =
        LineBundleClass.pullback (G.toFanHom.finiteFanSchemeHom R)
          (LineBundleClass.mk (Ω.isEffectiveCartier_rayDivisorIdeal R hΩ ρ).toInvertibleSheaf)⁻¹

variable (k : Type u) [Field k]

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
    ∀ (g : Ω.finiteFanScheme k ≅ I.blowup)
      (_ : g.hom ≫ I.blowupToBase = F.toFanHom.finiteFanSchemeHom k ≫ e.hom)
      (_ : LineBundleClass.pullback g.hom I.blowupExceptionalClass =
        (LineBundleClass.mk
          (Ω.isEffectiveCartier_rayDivisorIdeal k (Ψ.isRegular_starSubdivisionAlong hΨ σ.property)
            (Ψ.starSubdivisionAlongRay hΨ σ.property h₀)).toInvertibleSheaf)⁻¹),
      HasToricExceptionalClasses k Φ Ψ T e.hom →
      g.hom ≫ (T.snoc I).toBase = (F.trans H).toFanHom.finiteFanSchemeHom k ∧
        HasToricExceptionalClasses k Φ Ω (T.snoc I) g.hom := by
  intro Ω h₀ F g hg hlast hclasses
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
