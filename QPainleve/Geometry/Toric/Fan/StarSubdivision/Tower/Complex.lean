/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Boundary.Basic
public import QPainleve.Geometry.Toric.Fan.StarSubdivision.Tower.Basic

import QPainleve.Geometry.Toric.Fan.StarSubdivision.Transport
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

/-- Realize a nodal blowup tower over a pair identified with a complete regular
complex toric surface. The comparison at the top respects the projection and
identifies the reduced total boundary. -/
theorem exists_algebraicRealization_of_nodal_boundary_tower_of_iso
    {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {Φ : Fan i} {X Y : Scheme} {D : X.IdealSheafData}
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (hN : Module.finrank ℤ N = 2)
    {s : X ⟶ Spec (CommRingCat.of ℂ)} {n : ℕ} {T : BlowupTower X n Y}
    (hT : IsNodalBoundaryTower D s (𝟙 X) T)
    (q : Φ.algebraicRealization ≅ X) (hq : q.hom ≫ s = Φ.algebraicRealizationStructureMap)
    (hD : (D.comap q.hom).support = (Φ.boundaryIdeal hc.nonempty_cones).support) :
    ∃ (Ψ : Fan i) (_ : Ψ.IsRegular) (hΨ : Ψ.IsComplete) (H : Ψ.IsSubdivision Φ)
      (r : Ψ.algebraicRealization ≅ Y),
      r.hom ≫ T.toBase = H.toFanHom.algebraicMap ≫ q.hom ∧
      (D.comap T.toBase).radical.comap r.hom = Ψ.boundaryIdeal hΨ.nonempty_cones := by
  let e := Φ.finiteFanSchemeComplexIso
  have hs : (e ≪≫ q).hom ≫ s = Φ.finiteFanSchemeToSpec ℂ := by
    rw [Iso.trans_hom, Category.assoc, hq,
      Φ.finiteFanSchemeComplexIso_hom_comp_algebraicRealizationStructureMap]
  have hB : (D.comap (e ≪≫ q).hom).support =
      (Φ.toricBoundaryIdeal ℂ hc.nonempty_cones).support := by
    rw [Iso.trans_hom, comap_comp, ← Φ.comap_boundaryIdeal_finiteFanSchemeComplexIso,
      support_comap, hD, ← support_comap]
  obtain ⟨Ψ, hΨ, hcΨ, H, r, hr, hrD⟩ :=
    Φ.exists_toric_subdivision_of_nodal_boundary_tower_of_iso ℂ hΦ hc hN hT (e ≪≫ q) hs hB
  refine ⟨Ψ, hΨ, hcΨ, H, Ψ.finiteFanSchemeComplexIso.symm ≪≫ r, ?_, ?_⟩
  · simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hr,
      H.toFanHom.algebraicMap_eq_finiteFanSchemeHom, e]
  · rw [Iso.trans_hom, Iso.symm_hom, comap_comp, hrD,
      Ψ.comap_toricBoundaryIdeal_finiteFanSchemeComplexIso_inv]

end TauCeti.Toric.Fan
