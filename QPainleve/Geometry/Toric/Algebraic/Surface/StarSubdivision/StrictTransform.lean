/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Boundary.Basic
public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.StarSubdivision

import QPainleve.Geometry.Toric.Algebraic.BaseChange.Boundary.Subdivision
import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Node.Blowup
import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Reduced

/-!
# Strict transforms of toric boundaries under point blowups

On a regular toric surface, blowing up the distinguished point of a two-ray cone realizes the
star subdivision of that cone. This file relates the product of the strict transform of the
toric boundary and the exceptional divisor on the blowup to the toric boundary ideal sheaf of
the star-subdivided fan.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

variable (hΦ : Φ.IsRegular) (σ : Φ.cones) (h₀ : σ.val ≠ ⊥)

local notation "Ψ" => Φ.starSubdivisionAlong hΦ σ.property
local notation "F" => Φ.starSubdivisionAlong_isSubdivision hΦ σ.property h₀
local notation "π" => FanHom.schemeMap (IsSubdivision.toFanHom F) k
local notation "s" => Φ.distinguishedSection (R := k) σ
local notation "I" => Scheme.Hom.ker s

/-- The reduced boundary on the star subdivision at a two-dimensional cone is the
strict transform of the old boundary plus the exceptional divisor. The equality
uses the scheme-theoretic strict transform on the native point blowup. -/
theorem comap_strictTransform_mul_exceptional_eq_boundaryIdealSheaf
    (hN : Module.finrank ℤ N = 2)
    (e : (Ψ).finiteFanScheme k ≅ (I).blowup) (he : e.hom ≫ (I).blowupToBase = π) :
    let D := Φ.boundaryIdealSheaf k
    (((I).blowupMap D.subschemeι).ker * (I).comap (I).blowupToBase).comap e.hom =
      (Ψ).boundaryIdealSheaf k := by
  let D := Φ.boundaryIdealSheaf k
  have : IsReduced D.subscheme := Φ.isReduced_toricBoundary k
  have := Φ.isIntegral_exceptional_distinguishedSection k hΦ σ hN
  have hrad := radical_comap_blowupToBase_eq_ker_blowupMap_mul I D
    (Φ.boundaryIdealSheaf_le_ker_distinguishedSection k σ h₀)
  change (((I).blowupMap D.subschemeι).ker * (I).comap (I).blowupToBase).comap e.hom = _
  rw [← hrad]
  exact (F).radical_comap_boundaryIdealSheaf_of_iso k (I).blowupToBase e he

end TauCeti.Toric.Fan
