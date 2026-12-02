/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Centres
public import QPainleve.Geometry.Toric.BaseChange.Point.Basic
public import QPainleve.Geometry.Toric.Fan.StarSubdivision.Tower.Step

import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.Geometry.Toric.Fan.StarSubdivision.Boundary
import QPainleve.Geometry.Toric.Fan.StarSubdivision.Factorization

/-!
# Point blowup towers from toric subdivisions

A subdivision between regular surface fans factors as blowups at distinguished
closed points. The comparison is over the specified toric projection. The ordered
exceptional classes are the total pullbacks of the new ray divisors from the
steps where they first appear.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open QPainleve.BlowupTower TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.Fan

universe u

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

end TauCeti.Toric.Fan
