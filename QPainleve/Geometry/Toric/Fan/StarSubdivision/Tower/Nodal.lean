/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Nodal.Basic
public import QPainleve.Geometry.Toric.Fan.StarSubdivision.Tower.Basic
public import QPainleve.Geometry.Toric.Fan.Subdivision

import QPainleve.Geometry.Toric.BaseChange.Boundary.Node.Subdivision
import QPainleve.Geometry.Toric.Fan.StarSubdivision.Node

/-!
# Toric subdivisions and nodal blowup towers

Regular surface fan subdivisions give towers of blowups at boundary nodes.
Conversely, each center in a nodal blowup tower over a complete regular toric surface determines
the two-dimensional cone to subdivide at that step. The resulting toric projection
agrees with the projection of the specified tower, and the comparison identifies its
reduced boundary and ordered total exceptional classes. This is the toric part of the
normalization of logarithmic morphisms used in Lutz's appendix to Hacking and Keating,
[*Homological mirror symmetry for log Calabi–Yau surfaces*][HKL], Theorem 8.4.

[HKL]: https://arxiv.org/abs/2005.05010v3
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory QPainleve.BlowupTower TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i}

local notation "X[" Δ "]" => (finiteFanScheme k Δ)
local notation "s[" Δ "]" => (finiteFanSchemeToSpec k Δ)

/-- The toric projection of a subdivision of regular surface fans is an ordered tower
of blowups of boundary nodes. The isomorphism to the tower identifies the final
reduced boundary. Each exceptional class is pulled back from the new ray divisor
of a star subdivision between the base and final fans. -/
theorem IsSubdivision.exists_toric_subdivision_blowup_tower
    (h : Ψ.IsSubdivision Φ) (hΦ : Φ.IsRegular) (hΨ : Ψ.IsRegular)
    (hΦ₀ : Nonempty Φ.cones) (hN : Module.finrank ℤ N = 2) :
    ∃ (n : ℕ) (Y : Scheme) (T : QPainleve.BlowupTower (Φ.finiteFanScheme k) n Y)
      (e : (Ψ.finiteFanScheme k) ≅ Y),
      IsNodalBoundaryTower (Φ.toricBoundaryIdeal k hΦ₀) (Φ.finiteFanSchemeToSpec k)
        (𝟙 _) T ∧
      e.hom ≫ T.toBase = h.toFanHom.finiteFanSchemeHom k ∧
      ((Φ.toricBoundaryIdeal k hΦ₀).comap T.toBase).radical.comap e.hom =
        Ψ.toricBoundaryIdeal k (h.nonempty_cones_of_nonempty hΦ₀) ∧
      HasToricExceptionalClasses k Φ Ψ T e.hom := by
  obtain ⟨n, Y, T, e, hT, he, hmarks⟩ := h.exists_toric_subdivision_blowup_tower_with k hΦ hΨ hN
    (𝟙 _) (fun {_} f p ↦ ((Φ.toricBoundaryIdeal k hΦ₀).comap f).IsNodeOfReducedBoundary
      (f ≫ Φ.finiteFanSchemeToSpec k) p) (by
        intro Δ H hΔ σ hc Y f e he
        rw [Category.comp_id]
        exact (H.isNodeOfReducedBoundary_iff_of_iso k hΦ₀ ⟨σ⟩ f e he _).mp
          (Δ.isNodeOfReducedBoundary_distinguishedSection k hΔ σ hN hc))
  exact ⟨n, Y, T, e, hT, he, h.radical_comap_toricBoundaryIdeal_of_iso k _ hΦ₀ _ _ he, hmarks⟩

/-- Realize a specified nodal tower over a complete regular toric surface by a
subdivision of its fan. The isomorphism to the tower commutes with the original
projection and identifies the reduced boundary. Each exceptional marking is the
total pullback of the new ray divisor at the corresponding star subdivision. -/
theorem exists_toric_subdivision_of_nodal_boundary_tower
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (hN : Module.finrank ℤ N = 2)
    {n : ℕ} {Y : Scheme} {T : QPainleve.BlowupTower X[Φ] n Y}
    (hT : IsNodalBoundaryTower (Φ.toricBoundaryIdeal k hc.nonempty_cones) s[Φ] (𝟙 _) T) :
    ∃ (Ψ : Fan i) (_ : Ψ.IsRegular) (h : Ψ.IsSubdivision Φ) (e : X[Ψ] ≅ Y),
      e.hom ≫ T.toBase = h.toFanHom.finiteFanSchemeHom k ∧
      (((Φ.toricBoundaryIdeal k hc.nonempty_cones).comap T.toBase).radical).comap e.hom =
        Ψ.toricBoundaryIdeal k (h.nonempty_cones_of_nonempty hc.nonempty_cones) ∧
      HasToricExceptionalClasses k Φ Ψ T e.hom := by
  suffices ∃ (Ψ : Fan i) (_ : Ψ.IsRegular) (h : Ψ.IsSubdivision Φ) (e : X[Ψ] ≅ Y),
      e.hom ≫ T.toBase = h.toFanHom.finiteFanSchemeHom k ∧
      HasToricExceptionalClasses k Φ Ψ T e.hom by
    obtain ⟨Ψ, hΨ, h, e, he, hmarks⟩ := this
    exact ⟨Ψ, hΨ, h, e, he, h.radical_comap_toricBoundaryIdeal_of_iso k _ _ _ _ he, hmarks⟩
  induction hT with
  | nil =>
    let h := IsSubdivision.refl Φ
    have he : (Iso.refl X[Φ]).hom ≫ (nil (X := X[Φ])).toBase = h.toFanHom.finiteFanSchemeHom k := by
      simp
    exact ⟨Φ, hΦ, h, Iso.refl _, he, fun j ↦ j.elim0⟩
  | @snoc n Y T I hT p hp hI hnode ih =>
    obtain ⟨Δ, hΔ, H, e, he, hclasses⟩ := ih
    let D := (Φ.toricBoundaryIdeal k hc.nonempty_cones).comap T.toBase
    have hnode' : D.IsNodeOfReducedBoundary (T.toBase ≫ s[Φ]) p := by
      simpa only [Category.comp_id] using hnode
    obtain ⟨σ, hσ, -, g, hg, hlast⟩ :=
      H.exists_iso_starSubdivision_of_isNodeOfReducedBoundary k hc hΔ hN T.toBase e he hI hnode'
    let Ω := Δ.starSubdivisionAlong hΔ σ.property
    let F := Δ.starSubdivisionAlong_isSubdivision hΔ σ.property (ne_bot_of_card_toricRay_eq_two hσ)
    let h := F.trans H
    obtain ⟨hbase, hmarks⟩ := H.toric_blowup_tower_snoc k hΔ σ hσ T I e he g hg hlast hclasses
    exact ⟨Ω, Δ.isRegular_starSubdivisionAlong hΔ σ.property, h, g, hbase, hmarks⟩

end TauCeti.Toric.Fan
