/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Point.Basic
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf

import TauCeti.AlgebraicGeometry.Blowup.Pullback

/-!
# Blowups of distinguished points of fan schemes

The comparison between the complex and coefficient-field realizations identifies blowups
of distinguished points and their projections.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Scheme.IdealSheafData

namespace TauCeti.Toric.FanHom

variable {N N' V V' : Type} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'} {Φ : Fan i} {Ψ : Fan i'}

/-- Transport the blowup of a distinguished section and its projection to the complex
realization. -/
theorem exists_iso_blowup_distinguishedPointHom (f : FanHom Ψ Φ) (σ : Φ.cones)
    (g : Ψ.finiteFanScheme ℂ ≅ (Φ.distinguishedSection (R := ℂ) σ).ker.blowup)
    (hg : g.hom ≫ (Φ.distinguishedSection (R := ℂ) σ).ker.blowupToBase =
      f.finiteFanSchemeHom ℂ) :
    ∃ e : Ψ.algebraicRealization ≅ (Φ.distinguishedPointHom σ).ker.blowup,
      e.hom ≫ (Φ.distinguishedPointHom σ).ker.blowupToBase = f.algebraicMap := by
  refine ⟨Ψ.finiteFanSchemeComplexIso.symm ≪≫ g ≪≫
    blowupIso Φ.finiteFanSchemeComplexIso (Φ.comap_ker_distinguishedPointHom σ).symm, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, blowupIso_hom_blowupToBase,
    reassoc_of% hg, f.algebraicMap_eq_finiteFanSchemeHom]

end TauCeti.Toric.FanHom
