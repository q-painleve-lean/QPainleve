/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Boundary.Subdivision
public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Basic

import QPainleve.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Reduced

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
theorem comap_ker_blowupMap_rayIdealSheaf
    {I : (Ψ.finiteFanScheme R).IdealSheafData} (e : Φ.finiteFanScheme R ≅ I.blowup)
    (he : e.hom ≫ I.blowupToBase = h.toFanHom.finiteFanSchemeHom R) (ρ : Ψ.Ray)
    (hρ : (Ψ.rayGenericPoint R ρ).val ∉ I.support) :
    (I.blowupMap (Ψ.rayIdealSheaf R ρ).subschemeι).ker.comap e.hom =
      Φ.rayIdealSheaf R (h.liftRay ρ) := by
  let x := (Φ.rayGenericPoint R (h.liftRay ρ)).val
  have hx : I.blowupToBase (e.hom x) = (Ψ.rayGenericPoint R ρ).val := by
    rw [← Scheme.Hom.comp_apply, he]
    exact h.finiteFanSchemeHom_rayGenericPoint_liftRay R ρ
  have houtside : e.hom x ∉ ((I.comap I.blowupToBase).support : Set I.blowup) := by
    rwa [support_comap, Closeds.coe_preimage, Set.mem_preimage, hx]
  rw [Ψ.rayIdealSheaf_eq_vanishingIdeal_rayGenericPoint R, ← hx,
    I.ker_blowupMap_vanishingIdeal_closure_singleton houtside,
    comap_vanishingIdeal_closure_singleton_apply,
    Φ.rayIdealSheaf_eq_vanishingIdeal_rayGenericPoint R]

end TauCeti.Toric.Fan.IsSubdivision
