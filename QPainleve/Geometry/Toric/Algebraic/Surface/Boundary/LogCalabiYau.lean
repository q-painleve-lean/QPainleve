/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LogCalabiYau.Basic
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Canonical
public import TauCeti.AlgebraicGeometry.LogCalabiYau.Basic

import QPainleve.Geometry.Toric.Algebraic.Fan.Subdivision.Projective
import TauCeti.Geometry.Toric.Algebraic.BaseChange.Boundary.Strata
import TauCeti.Geometry.Toric.Algebraic.BaseChange.FieldFibres

/-!
# Smooth complete toric surfaces as log Calabi–Yau pairs

A smooth complete toric surface over a perfect field together with its reduced toric boundary
satisfies Tau Ceti's `IsLogCalabiYauPair` predicate in dimension two and packages directly as a
`QPainleve.SurfacePair`.

## Main declarations

* `TauCeti.Toric.Fan.IsRegular.isLogCalabiYauPair_boundaryIdealSheaf`: the toric boundary of a
  complete regular rank-two fan defines a log Calabi–Yau pair of dimension two.
* `QPainleve.SurfacePair.ofToricFan`: packages a complete regular toric surface and its boundary
  as a `SurfacePair`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Module QPainleve
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

universe u

namespace TauCeti.Toric.Fan

variable (F : Type u) [Field F] [PerfectField F] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- The reduced toric boundary of a complete regular rank-two fan over a perfect field defines a
two-dimensional log Calabi–Yau pair in Tau Ceti's sense. -/
theorem IsRegular.isLogCalabiYauPair_boundaryIdealSheaf
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    [SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F))] :
    (Φ.boundaryIdealSheaf F).IsLogCalabiYauPair F 2 := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  have hProj : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b
  have hGeomInt : GeometricallyIntegral (Φ.finiteFanScheme F ↘ Spec (.of F)) := by
    rw [Φ.finiteFanScheme_over F]
    infer_instance
  have hNC : (Φ.boundaryIdealSheaf F).IsRelativeNormalCrossings
      (Φ.finiteFanScheme F ↘ Spec (.of F)) := by
    rw [Φ.finiteFanScheme_over F]
    exact (hΦ.isRelativeStrictNormalCrossings_boundaryIdealSheaf F).isRelativeNormalCrossings
  refine ⟨hProj, hGeomInt, hNC, ?_⟩
  exact (Φ.canonicalClass_boundaryIdeal F hΦ hc b hNC.isEffectiveCartier).symm

end TauCeti.Toric.Fan

namespace QPainleve.SurfacePair

open TauCeti.Toric

variable (F : Type u) [Field F] [PerfectField F] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- Package a complete regular toric surface together with its reduced toric boundary as a
`SurfacePair`. -/
abbrev ofToricFan (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    [SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F))] : SurfacePair F :=
  SurfacePair.ofIsLogCalabiYauPair (hΦ.isLogCalabiYauPair_boundaryIdealSheaf F hc b)

/-- A complete regular toric surface with its reduced boundary is a log Calabi–Yau surface pair. -/
theorem isLogCalabiYau_ofToricFan (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    [SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F))] :
    (ofToricFan F hΦ hc b).IsLogCalabiYau :=
  hΦ.isLogCalabiYauPair_boundaryIdealSheaf F hc b

end QPainleve.SurfacePair
