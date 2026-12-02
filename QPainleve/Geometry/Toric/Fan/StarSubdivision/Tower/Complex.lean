/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Boundary.Basic
public import QPainleve.Geometry.Toric.Fan.StarSubdivision.Tower.Basic

import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition

/-!
# Nodal blowup towers in the complex toric realization

The comparison with the fan scheme over `ℂ` identifies the subdivision
projection and the reduced boundary of a nodal blowup tower.
-/

public section

open AlgebraicGeometry CategoryTheory QPainleve QPainleve.BlowupTower
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i}

/-- The morphism of complex realizations induced by a subdivision of nonempty
regular surface fans is a modification. -/
theorem IsSubdivision.isModification_algebraicMap (h : Ψ.IsSubdivision Φ)
    (hΦ : Φ.IsRegular) (hΨ : Ψ.IsRegular) (hΦ₀ : Nonempty Φ.cones)
    (hN : Module.finrank ℤ N = 2) : IsModification h.toFanHom.algebraicMap := by
  have := h.isModification_finiteFanSchemeHom ℂ hΦ hΨ hΦ₀ hN
  rw [h.toFanHom.algebraicMap_eq_finiteFanSchemeHom]
  infer_instance

/-- A subdivision of nonempty regular surface fans realizes a nodal blowup
tower over the complex toric surface, with projection the subdivision morphism. -/
theorem IsSubdivision.exists_algebraicRealization_blowup_tower
    (h : Ψ.IsSubdivision Φ) (hΦ : Φ.IsRegular) (hΨ : Ψ.IsRegular)
    (hΦ₀ : Nonempty Φ.cones) (hN : Module.finrank ℤ N = 2) :
    ∃ (n : ℕ) (Y : Scheme) (T : QPainleve.BlowupTower Φ.algebraicRealization n Y)
      (e : Ψ.algebraicRealization ≅ Y),
      IsNodalBoundaryTower (Φ.boundaryIdeal hΦ₀) Φ.algebraicRealizationStructureMap (𝟙 _) T ∧
      e.hom ≫ T.toBase = h.toFanHom.algebraicMap := by
  obtain ⟨n, _, U, a, hn, ha, -, -⟩ :=
    h.exists_toric_subdivision_blowup_tower ℂ hΦ hΨ hΦ₀ hN
  rw [← Φ.comap_boundaryIdeal_finiteFanSchemeComplexIso hΦ₀] at hn
  obtain ⟨Y, T, e, hT, he, -⟩ :=
    hn.exists_transport_of_iso (k := Φ.finiteFanSchemeComplexIso.symm)
      (Φ.finiteFanSchemeComplexIso.inv_comp_eq.mpr
        Φ.finiteFanSchemeComplexIso_hom_comp_algebraicRealizationStructureMap.symm)
  refine ⟨n, Y, T, Ψ.finiteFanSchemeComplexIso.symm ≪≫ a ≪≫ e.symm, hT, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, he, Iso.symm_inv,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% ha,
    ← h.toFanHom.algebraicMap_eq_finiteFanSchemeHom]

end TauCeti.Toric.Fan
