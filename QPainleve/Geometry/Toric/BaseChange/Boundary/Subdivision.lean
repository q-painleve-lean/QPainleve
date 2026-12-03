/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.Boundary.Basic

import QPainleve.AlgebraicGeometry.IdealSheaf.Restriction
import QPainleve.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import QPainleve.Geometry.Toric.BaseChange.Subfan

/-!
# Toric boundary ideals under subdivision

The reduced inverse image is the boundary of the subdividing fan.
Surviving ray divisors retain their generic points under the subdivision map.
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
  let := hΦ
  let := hΨ
  rw [Ψ.toricBoundaryIdeal_def R hΨ, Φ.toricBoundaryIdeal_def R hΦ, radical_comap_vanishingIdeal]
  apply congrArg vanishingIdeal
  apply Closeds.ext
  rw [Closeds.coe_preimage, Closeds.coe_mk, Closeds.coe_mk, Set.preimage_compl]
  apply congrArg (·ᶜ)
  rw [Φ.zeroConeChartι_def R (Φ.bot_mem hΦ.some.property),
    Ψ.zeroConeChartι_def R (Ψ.bot_mem hΨ.some.property)]
  exact h.preimage_range_affineChartι R _ _

/-- An isomorphism over a subdivision identifies the reduced inverse image of the
original toric boundary with the boundary of the subdividing fan. -/
theorem radical_comap_toricBoundaryIdeal_of_iso {Y : Scheme.{u}}
    (f : Y ⟶ Ψ.finiteFanScheme R) (e : Φ.finiteFanScheme R ≅ Y)
    (he : e.hom ≫ f = h.toFanHom.finiteFanSchemeHom R) :
    (((Ψ.toricBoundaryIdeal R hΨ).comap f).radical).comap e.hom = Φ.toricBoundaryIdeal R hΦ := by
  rw [← radical_comap_of_isOpenImmersion, ← comap_comp, he,
    h.radical_comap_toricBoundaryIdeal R hΦ hΨ]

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

end Fan.IsSubdivision

end TauCeti.Toric
