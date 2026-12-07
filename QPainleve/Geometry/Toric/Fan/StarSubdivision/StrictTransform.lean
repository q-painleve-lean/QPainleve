/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.Boundary.Basic
public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.StarSubdivision

import QPainleve.AlgebraicGeometry.Blowup.StrictTransform.Reduced
import QPainleve.Geometry.Toric.BaseChange.Boundary.Subdivision
import QPainleve.Geometry.Toric.BaseChange.Point.Blowup.Basic

/-!
# Strict transforms of toric boundaries under point blowups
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
local notation "π" => FanHom.finiteFanSchemeHom k (IsSubdivision.toFanHom F)
local notation "s" => Φ.distinguishedSection (R := k) σ
local notation "I" => Scheme.Hom.ker s

/-- The reduced boundary on the star subdivision at a two-dimensional cone is the
strict transform of the old boundary plus the exceptional divisor. The equality
uses the scheme-theoretic strict transform on the native point blowup. -/
theorem comap_strictTransform_mul_exceptional_eq_toricBoundaryIdeal
    (hN : Module.finrank ℤ N = 2) (hn : Nonempty (Ψ).cones)
    (e : (Ψ).finiteFanScheme k ≅ (I).blowup) (he : e.hom ≫ (I).blowupToBase = π) :
    let D := Φ.toricBoundaryIdeal k ⟨σ⟩
    (((I).blowupMap D.subschemeι).ker * (I).comap (I).blowupToBase).comap e.hom =
      (Ψ).toricBoundaryIdeal k hn := by
  let D := Φ.toricBoundaryIdeal k ⟨σ⟩
  have : IsReduced D.subscheme := Φ.isReduced_toricBoundary k ⟨σ⟩
  have := Φ.isIntegral_exceptional_distinguishedSection k hΦ σ hN
  have hrad := radical_comap_blowupToBase_eq_ker_blowupMap_subschemeι_mul I D
    (Φ.toricBoundaryIdeal_le_ker_distinguishedSection k σ h₀)
  change (((I).blowupMap D.subschemeι).ker * (I).comap (I).blowupToBase).comap e.hom = _
  rw [← hrad]
  exact (F).radical_comap_toricBoundaryIdeal_of_iso k hn ⟨σ⟩ (I).blowupToBase e he

end TauCeti.Toric.Fan
