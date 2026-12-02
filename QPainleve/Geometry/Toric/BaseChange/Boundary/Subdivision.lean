/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.Node.Locus
public import QPainleve.Geometry.Toric.BaseChange.Boundary.Basic
public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform

import QPainleve.AlgebraicGeometry.Blowup.StrictTransform.Reduced
import QPainleve.AlgebraicGeometry.IdealSheaf.Restriction
import QPainleve.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import QPainleve.Geometry.Toric.BaseChange.Subfan

/-!
# Toric boundary ideals under subdivision

The reduced inverse image is the boundary of the subdividing fan.
The comparison also identifies nodes on the reduced boundary. Surviving rays give
strict transforms when their generic points lie outside the center.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.Toric

namespace Fan.IsSubdivision

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*} [AddCommGroup N]
  [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Φ Ψ : Fan i}
  (h : Φ.IsSubdivision Ψ) (hΦ : Nonempty Φ.cones) (hΨ : Nonempty Ψ.cones)

/-- Taking the reduced inverse image of the toric boundary gives the subdividing fan's boundary. -/
theorem radical_comap_toricBoundaryIdeal :
    ((Ψ.toricBoundaryIdeal R hΨ).comap (h.toFanHom.finiteFanSchemeHom R)).radical =
      Φ.toricBoundaryIdeal R hΦ := by
  rw [← vanishingIdeal_support]
  conv_rhs => rw [toricBoundaryIdeal_def]
  congr 1
  apply SetLike.coe_injective
  rw [support_comap, Closeds.coe_preimage, Ψ.support_toricBoundaryIdeal R,
    Set.preimage_compl, h.preimage_range_affineChartι R
      (Φ.bot_mem hΦ.some.property) (Ψ.bot_mem hΨ.some.property)]
  rfl

/-- An isomorphism over a subdivision identifies the reduced inverse image of the
original toric boundary with the boundary of the subdividing fan. -/
theorem radical_comap_toricBoundaryIdeal_of_iso {Y : Scheme.{u}}
    (f : Y ⟶ Ψ.finiteFanScheme R) (e : Φ.finiteFanScheme R ≅ Y)
    (he : e.hom ≫ f = h.toFanHom.finiteFanSchemeHom R) :
    (((Ψ.toricBoundaryIdeal R hΨ).comap f).radical).comap e.hom = Φ.toricBoundaryIdeal R hΦ := by
  rw [← radical_comap_of_isOpenImmersion, ← comap_comp, he,
    h.radical_comap_toricBoundaryIdeal R hΦ hΨ]

/-- The reduced boundary on a model over a subdivision has a node exactly where the
subdividing fan has a boundary node. -/
theorem isNodeOfReducedBoundary_iff_of_iso (k : Type u) [Field k]
    (h : Ψ.IsSubdivision Φ)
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

variable [IsDomain R] [IsNoetherianRing R]

/-- The generic point of a surviving ray maps to the original ray point. -/
theorem finiteFanSchemeHom_rayBoundaryChartPoint_liftRay
    (hregΦ : Φ.IsRegular) (hregΨ : Ψ.IsRegular) (ρ : Ψ.Ray) :
    h.toFanHom.finiteFanSchemeHom R (Φ.rayBoundaryChartPoint (R := R) hregΦ (h.liftRay ρ)).val =
      (Ψ.rayBoundaryChartPoint (R := R) hregΨ ρ).val := by
  have hchart : Φ.affineChartι R (h.liftRay ρ).toCone ≫ h.toFanHom.finiteFanSchemeHom R =
      Ψ.affineChartι R ρ.toCone :=
    h.affineChartι_comp_finiteFanSchemeHom R (h.ray_mem ρ) ρ.toCone.property
  rw [Fan.coe_rayBoundaryChartPoint, ← Scheme.Hom.comp_apply, hchart,
    Fan.coe_rayBoundaryChartPoint, h.liftRay_toToricRay]
  rfl

/-- A surviving ray whose generic point lies outside the blowup center defines the
strict transform of its original ray divisor. -/
theorem comap_ker_blowupMap_rayDivisorIdeal (hregΦ : Φ.IsRegular) (hregΨ : Ψ.IsRegular)
    {I : (Ψ.finiteFanScheme R).IdealSheafData} (e : Φ.finiteFanScheme R ≅ I.blowup)
    (he : e.hom ≫ I.blowupToBase = h.toFanHom.finiteFanSchemeHom R) (ρ : Ψ.Ray)
    (hρ : (Ψ.rayBoundaryChartPoint (R := R) hregΨ ρ).val ∉ I.support) :
    (I.blowupMap (Ψ.rayDivisorIdeal R hregΨ ρ).subschemeι).ker.comap e.hom =
      Φ.rayDivisorIdeal R hregΦ (h.liftRay ρ) := by
  let x := (Φ.rayBoundaryChartPoint (R := R) hregΦ (h.liftRay ρ)).val
  have hx : I.blowupToBase (e.hom x) = (Ψ.rayBoundaryChartPoint (R := R) hregΨ ρ).val := by
    rw [← Scheme.Hom.comp_apply, he]
    exact h.finiteFanSchemeHom_rayBoundaryChartPoint_liftRay R hregΦ hregΨ ρ
  have houtside : e.hom x ∉ ((I.comap I.blowupToBase).support : Set I.blowup) := by
    rwa [support_comap, Closeds.coe_preimage, Set.mem_preimage, hx]
  rw [Ψ.rayDivisorIdeal_def R, ← hx, I.ker_blowupMap_vanishingIdeal_closure_singleton _ houtside,
    comap_vanishingIdeal_closure_singleton_apply, Φ.rayDivisorIdeal_def R]

end Fan.IsSubdivision

end TauCeti.Toric
