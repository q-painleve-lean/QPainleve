/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.Boundary.Subdivision
public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Basic

import QPainleve.AlgebraicGeometry.Blowup.StrictTransform.Reduced
import QPainleve.AlgebraicGeometry.IdealSheaf.VanishingIdeal

/-!
# Strict transforms of toric ray divisors

A surviving ray divisor is the strict transform of its original divisor
when its generic point lies outside the blowup center.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.Toric.Fan.IsSubdivision

universe u

variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
  {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i} (h : Φ.IsSubdivision Ψ)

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

end TauCeti.Toric.Fan.IsSubdivision
