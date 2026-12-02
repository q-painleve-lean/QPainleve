/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Nodal.Basic
public import QPainleve.Geometry.Toric.Fan.StarSubdivision.Tower.Step
public import QPainleve.Geometry.Toric.Fan.Subdivision
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic

import QPainleve.AlgebraicGeometry.Blowup.Tower.Modification
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.Geometry.Toric.BaseChange.Boundary.Node
import QPainleve.Geometry.Toric.BaseChange.Boundary.Subdivision
import QPainleve.Geometry.Toric.Fan.StarSubdivision.Boundary
import QPainleve.Geometry.Toric.Fan.StarSubdivision.Factorization
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition

/-!
# Nodal blowup towers from toric subdivisions

A subdivision between regular surface fans factors as point blowups of boundary
nodes. The comparison is over the specified toric projection. The ordered
exceptional classes are the total pullbacks of the new ray divisors from the
steps where they first appear.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open QPainleve.BlowupTower TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.Fan

universe u

section

variable (k : Type u) [Field k] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i}

/-- Factor a regular subdivision into closed point blowups satisfying a prescribed
point condition. It suffices to check the condition at the distinguished sections
of the intermediate two-ray cones under the comparison over the base fan. -/
theorem IsSubdivision.exists_toric_subdivision_blowup_tower_with
    (h : Ψ.IsSubdivision Φ) (hΦ : Φ.IsRegular) (hΨ : Ψ.IsRegular)
    (hN : Module.finrank ℤ N = 2) {S : Scheme} (π : Φ.finiteFanScheme k ⟶ S)
    (P : PointCondition S)
    (hP : ∀ {Δ : Fan i} (H : Δ.IsSubdivision Φ) (_ : Δ.IsRegular) (σ : Δ.cones),
      Nat.card (ToricRay σ.val) = 2 → ∀ {Y : Scheme} (f : Y ⟶ Φ.finiteFanScheme k)
      (e : Δ.finiteFanScheme k ≅ Y), e.hom ≫ f = H.toFanHom.finiteFanSchemeHom k →
      P (f ≫ π) (e.hom (Δ.distinguishedSection (R := k) σ (IsLocalRing.closedPoint k)))) :
    ∃ (n : ℕ) (Y : Scheme) (T : QPainleve.BlowupTower (Φ.finiteFanScheme k) n Y)
      (e : Ψ.finiteFanScheme k ≅ Y), IsPointTowerWith P π T ∧
        e.hom ≫ T.toBase = h.toFanHom.finiteFanSchemeHom k ∧
        HasToricExceptionalClasses k Φ Ψ T e.hom := by
  have hchain := h.exists_starSubdivision_factorization hΦ hΨ hN
  clear hΦ hΨ
  revert h
  induction hchain with
  | refl =>
    intro h
    have he : (Iso.refl (Φ.finiteFanScheme k)).hom ≫ (nil (X := (Φ.finiteFanScheme k))).toBase =
        h.toFanHom.finiteFanSchemeHom k := by simp
    exact ⟨0, _, .nil, Iso.refl _, .nil, he, fun j ↦ j.elim0⟩
  | @tail Δ Ψ hpre hstep ih =>
    intro h
    have hΔΦ := isSubdivision_of_starSubdivision_chain hpre
    obtain ⟨hΔ, σ, hc⟩ := hstep
    obtain ⟨n, Y, T, e, hT, he, hclasses⟩ := ih hΔΦ
    let s := Δ.distinguishedSection (R := k) σ
    let p := s ≫ e.hom
    let J := p.ker
    have hJ : J.comap e.hom = s.ker := s.comap_ker_comp_of_isClosedImmersion e.hom
    obtain ⟨g, hg, hlast⟩ :=
      exists_iso_blowup_starSubdivisionAlong_of_comap_eq k hΔ σ hN hc e J hJ
    obtain ⟨hbase, hmarks⟩ :=
      hΔΦ.toric_blowup_tower_snoc k hΔ σ hc T J e he g hg hlast hclasses
    let x := IsLocalRing.closedPoint k
    have hp : IsClosed ({p x} : Set Y) := by
      change IsClosed ({(Scheme.homeoOfIso e) (s x)} : Set Y)
      rw [← Set.image_singleton, (Scheme.homeoOfIso e).isClosed_image]
      exact Δ.isClosed_singleton_distinguishedSection k σ
    exact ⟨n + 1, _, T.snoc J, g,
      hT.snoc (p x) hp p.ker_eq_ker_fromSpecResidueField (hP hΔΦ hΔ σ hc T.toBase e he),
      hbase, hmarks⟩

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

/-- The morphism induced by a subdivision of nonempty regular surface fans
is proper and birational, since it factors into blowups of boundary nodes. -/
theorem IsSubdivision.isModification_finiteFanSchemeHom (h : Ψ.IsSubdivision Φ)
    (hΦ : Φ.IsRegular) (hΨ : Ψ.IsRegular) (hΦ₀ : Nonempty Φ.cones)
    (hN : Module.finrank ℤ N = 2) : IsModification (h.toFanHom.finiteFanSchemeHom k) := by
  let : Nonempty Φ.cones := hΦ₀
  obtain ⟨_, _, T, e, hT, he, -, -⟩ :=
    h.exists_toric_subdivision_blowup_tower k hΦ hΨ hΦ₀ hN
  let s := (Φ.finiteFanSchemeToSpec k)
  let : SmoothOfRelativeDimension 2 s :=
    hN ▸ Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec (R := k) hΦ
  have : IsModification T.toBase :=
    hT.isClosedPointTower.isModification_of_smoothOfRelativeDimension_two s
  rw [← he]
  infer_instance

end

end TauCeti.Toric.Fan
