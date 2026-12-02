/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.Node.Locus
public import QPainleve.Geometry.Toric.BaseChange.Boundary.Subdivision

import QPainleve.AlgebraicGeometry.IdealSheaf.Restriction

/-!
# Boundary nodes under toric subdivision

A comparison isomorphism identifies nodes of the reduced inverse image of the toric
boundary with nodes of the subdividing fan's boundary.
-/

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.Toric.Fan.IsSubdivision

universe u

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The reduced boundary on a model over a subdivision has a node exactly where the
subdividing fan has a boundary node. -/
theorem isNodeOfReducedBoundary_iff_of_iso (k : Type u) [Field k]
    {Φ Ψ : Fan i} (h : Ψ.IsSubdivision Φ)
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

end TauCeti.Toric.Fan.IsSubdivision
