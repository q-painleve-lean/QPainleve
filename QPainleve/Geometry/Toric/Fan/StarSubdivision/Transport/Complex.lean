/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Boundary.Basic
public import QPainleve.Geometry.Toric.Fan.StarSubdivision.Transport.Basic

/-!
# Nodal towers over identified complex toric pairs

The converse for a specified nodal tower transports the subdivision projection
and the reduced total boundary to the complex algebraic realization.
-/

public section

open AlgebraicGeometry CategoryTheory QPainleve QPainleve.BlowupTower
open Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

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
