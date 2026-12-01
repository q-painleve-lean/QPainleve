/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Boundary.Ideal
public import TauCeti.AlgebraicGeometry.Blowup.Pullback

import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# Distinguished blowup centers in the complex realization

The comparison with the coefficient-field realization identifies blowup
projections and the pullbacks of the distinguished center ideals.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Scheme.IdealSheafData

namespace TauCeti.Toric

variable {N N' V V' : Type} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'} {Φ : Fan i} {Ψ : Fan i'}

private theorem Fan.comap_ker_distinguishedPointHom (σ : Φ.cones) :
    (Φ.distinguishedPointHom σ).ker.comap Φ.finiteFanSchemeComplexIso.hom =
      (Φ.distinguishedSection (R := ℂ) σ).ker := by
  rw [← Φ.distinguishedSection_comp_finiteFanSchemeComplexIso_hom,
    Scheme.Hom.comap_ker_comp_of_isClosedImmersion]

/-- Transport the blowup of a distinguished section and its projection to the complex
realization. -/
theorem FanHom.exists_iso_blowup_distinguishedPointHom (f : FanHom Ψ Φ) (σ : Φ.cones)
    (g : Ψ.finiteFanScheme ℂ ≅ (Φ.distinguishedSection (R := ℂ) σ).ker.blowup)
    (hg : g.hom ≫ (Φ.distinguishedSection (R := ℂ) σ).ker.blowupToBase =
      f.finiteFanSchemeHom ℂ) :
    ∃ e : Ψ.algebraicRealization ≅ (Φ.distinguishedPointHom σ).ker.blowup,
      e.hom ≫ (Φ.distinguishedPointHom σ).ker.blowupToBase = f.algebraicMap := by
  refine ⟨Ψ.finiteFanSchemeComplexIso.symm ≪≫ g ≪≫
    blowupIso Φ.finiteFanSchemeComplexIso (Φ.comap_ker_distinguishedPointHom σ).symm, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, blowupIso_hom_blowupToBase,
    reassoc_of% hg, f.algebraicMap_eq_finiteFanSchemeHom]

/-- If the pullback of a distinguished center is a ray divisor, the same
identification holds on the complex realization. -/
theorem FanHom.comap_ker_distinguishedPointHom_eq_rayBoundaryIdeal
    (f : FanHom Ψ Φ) (σ : Φ.cones) (hΨ : Ψ.IsRegular) (ρ : Ψ.Ray)
    (h : (Φ.distinguishedSection (R := ℂ) σ).ker.comap (f.finiteFanSchemeHom ℂ) =
      Ψ.rayDivisorIdeal ℂ hΨ ρ) :
    (Φ.distinguishedPointHom σ).ker.comap f.algebraicMap = Ψ.rayBoundaryIdeal hΨ ρ := by
  rw [f.algebraicMap_eq_finiteFanSchemeHom, comap_comp, comap_comp,
    Φ.comap_ker_distinguishedPointHom, h, ← Ψ.comap_rayBoundaryIdeal_finiteFanSchemeComplexIso,
    ← comap_comp, Iso.inv_hom_id, comap_id]

end TauCeti.Toric
