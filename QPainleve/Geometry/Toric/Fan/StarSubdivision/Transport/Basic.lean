/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.StarSubdivision.Tower.Nodal

import QPainleve.AlgebraicGeometry.IdealSheaf.Restriction
import QPainleve.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import QPainleve.Geometry.Toric.BaseChange.Boundary.Subdivision

/-!
# Toric realization of a nodal tower over an identified toric pair

When the base pair is identified with a toric surface, its specified nodal tower
is realized by a subdivision over that same base isomorphism. The top comparison
identifies the reduced total boundary.
-/

public section

open AlgebraicGeometry CategoryTheory QPainleve QPainleve.BlowupTower
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} {X Y : Scheme.{u}} {D : X.IdealSheafData}

local notation "S" => Spec (CommRingCat.of k)

/-- Realize a specified nodal blowup tower over a pair identified with a complete
regular toric surface. Agreement of the boundary supports at the base suffices.
The subdivision morphism agrees with the given projection, and the top
comparison identifies the reduced total boundary ideal. -/
theorem exists_toric_subdivision_of_nodal_boundary_tower_of_iso
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (hN : Module.finrank ℤ N = 2)
    {s : X ⟶ S} {n : ℕ} {T : BlowupTower X n Y}
    (hT : IsNodalBoundaryTower D s (𝟙 X) T)
    (q : Φ.finiteFanScheme k ≅ X) (hq : q.hom ≫ s = Φ.finiteFanSchemeToSpec k)
    (hD : (D.comap q.hom).support = (Φ.toricBoundaryIdeal k hc.nonempty_cones).support) :
    ∃ (Ψ : Fan i) (_ : Ψ.IsRegular) (hΨ : Ψ.IsComplete) (H : Ψ.IsSubdivision Φ)
      (r : Ψ.finiteFanScheme k ≅ Y),
      r.hom ≫ T.toBase = H.toFanHom.finiteFanSchemeHom k ≫ q.hom ∧
      ((D.comap T.toBase).radical).comap r.hom = Ψ.toricBoundaryIdeal k hΨ.nonempty_cones := by
  let P := T.transport q.symm
  obtain ⟨Ψ, hreg, H, t, ht, -⟩ :=
    exists_toric_subdivision_of_nodal_boundary_tower k hΦ hc hN (hT.transport q hq hD)
  let r := t ≪≫ P.iso.symm
  have hr : r.hom ≫ T.toBase ≫ q.inv = H.toFanHom.finiteFanSchemeHom k := by
    have hbase : P.tower.toBase = P.iso.inv ≫ T.toBase ≫ q.inv :=
      P.iso.eq_inv_comp.mpr P.isLift.hom_toBase
    simpa only [r, Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hbase] using ht
  refine ⟨Ψ, hreg, H.isComplete_iff.mpr hc, H, r, q.comp_inv_eq.mp (by rwa [Category.assoc]), ?_⟩
  have hrad : D.radical = ((Φ.toricBoundaryIdeal k hc.nonempty_cones).comap q.inv).radical :=
    radical_eq_of_support_comap_eq q.hom (by
      simpa only [← comap_comp, Iso.hom_inv_id, comap_id] using hD)
  rw [← radical_comap_radical D, hrad, radical_comap_radical, ← comap_comp]
  exact H.radical_comap_toricBoundaryIdeal_of_iso k _ hc.nonempty_cones _ r hr

end TauCeti.Toric.Fan
