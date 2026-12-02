/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.Boundary.Node.Basic
public import QPainleve.Geometry.Toric.Fan.StarSubdivision.Boundary
public import QPainleve.Geometry.Toric.Fan.Subdivision

import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.Geometry.Toric.BaseChange.Boundary.Node.Subdivision

/-!
# Star subdivisions at boundary nodes

A node of the reduced boundary determines the two-ray cone whose star subdivision
realizes the blowup. The new ray divisor gives the exceptional class.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i}

local notation "X[" Δ "]" => (finiteFanScheme k Δ)
local notation "s[" Δ "]" => (finiteFanSchemeToSpec k Δ)
local notation "classOf(" h ")" => (LineBundleClass.mk (IsEffectiveCartier.toInvertibleSheaf h))⁻¹

/-- A closed node of the reduced boundary on a model of a subdivision determines a
two-ray cone on that subdivision. Blowing up the actual center ideal is the star
subdivision at this cone, with the new ray class equal to the exceptional class. -/
theorem IsSubdivision.exists_iso_starSubdivision_of_isNodeOfReducedBoundary
    (h : Ψ.IsSubdivision Φ) (hc : Φ.IsComplete)
    (hΨ : Ψ.IsRegular) (hN : Module.finrank ℤ N = 2) {Y : Scheme}
    (f : Y ⟶ X[Φ]) (e : X[Ψ] ≅ Y) (he : e.hom ≫ f = h.toFanHom.finiteFanSchemeHom k)
    {p : Y} {I : Y.IdealSheafData} (hI : I = (Y.fromSpecResidueField p).ker)
    (hp : ((Φ.toricBoundaryIdeal k hc.nonempty_cones).comap f).IsNodeOfReducedBoundary
      (f ≫ s[Φ]) p) :
    ∃ (σ : Ψ.cones) (hσ : Nat.card (ToricRay σ.val) = 2),
      let Ω := Ψ.starSubdivisionAlong hΨ σ.property
      let hΩ := Ψ.isRegular_starSubdivisionAlong hΨ σ.property
      let h₀ := ne_bot_of_card_toricRay_eq_two hσ
      let F := Ψ.starSubdivisionAlong_isSubdivision hΨ σ.property h₀
      let ρ := Ψ.starSubdivisionAlongRay hΨ σ.property h₀
      I.comap e.hom = (Ψ.distinguishedSection (R := k) σ).ker ∧
      ∃ g : X[Ω] ≅ I.blowup,
        g.hom ≫ I.blowupToBase = F.toFanHom.finiteFanSchemeHom k ≫ e.hom ∧
        LineBundleClass.pullback g.hom I.blowupExceptionalClass =
          classOf(Ω.isEffectiveCartier_rayDivisorIdeal k hΩ ρ) := by
  let x := e.inv p
  have hx : e.hom x = p := by simp [x]
  let : Nonempty Ψ.cones := h.nonempty_cones_of_nonempty hc.nonempty_cones
  have hnode : (Ψ.toricBoundaryIdeal k inferInstance).IsNodeOfReducedBoundary s[Ψ] x :=
    (h.isNodeOfReducedBoundary_iff_of_iso k hc.nonempty_cones inferInstance f e he x).mpr
      (hx.symm ▸ hp)
  obtain ⟨σ, ⟨hσ, hpoint⟩, -⟩ :=
    (Ψ.isNodeOfReducedBoundary_iff_existsUnique_twoRayCone k hΨ
      (h.isComplete_iff.mpr hc) hN).mp hnode
  let q := Ψ.distinguishedSection (R := k) σ
  have hcenter : I.comap e.hom = q.ker := by
    rw [hI, ← hx, e.hom.comap_ker_fromSpecResidueField_apply,
      q.ker_eq_ker_fromSpecResidueField, hpoint]
  exact ⟨σ, hσ, hcenter,
    exists_iso_blowup_starSubdivisionAlong_of_comap_eq k hΨ σ hN hσ e I hcenter⟩

end TauCeti.Toric.Fan
