/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LogCalabiYau.Marked
public import QPainleve.Geometry.Toric.Algebraic.Fan.Rationality
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Canonical
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.DualGraph
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Prestable
public import QPainleve.Geometry.Toric.Algebraic.Surface.CyclicOrder.RayCycle
public import TauCeti.AlgebraicGeometry.LogCalabiYau.Basic

import QPainleve.Geometry.Toric.Algebraic.Fan.Subdivision.Projective
import TauCeti.Geometry.Toric.Algebraic.BaseChange.Boundary.Strata
import TauCeti.Geometry.Toric.Algebraic.BaseChange.FieldFibres

/-!
# Smooth complete toric surfaces as log Calabi–Yau pairs

A smooth complete toric surface over a perfect field together with its reduced toric boundary
satisfies Tau Ceti's `IsLogCalabiYauPair` predicate in dimension two and packages directly as a
`QPainleve.SurfacePair`. Over a separably closed perfect field, a positively oriented cyclic ray
numbering further equips the boundary with its canonical `Scheme.NodalCycleNumbering`, packaging
the toric surface as a `QPainleve.CyclePair` (Looijenga pair).

## Main declarations

* `TauCeti.Toric.Fan.IsRegular.isLogCalabiYauPair_boundaryIdealSheaf`: the toric boundary of a
  complete regular rank-two fan defines a log Calabi–Yau pair of dimension two.
* `TauCeti.Toric.Fan.nodalCycleNumberingOfCyclicRays`: the canonical nodal cycle numbering of a
  toric boundary from a positively oriented cyclic numbering of its rays.
* `QPainleve.SurfacePair.ofToricFan`: packages a complete regular toric surface and its boundary
  as a `SurfacePair`.
* `QPainleve.CyclePair.ofToricFan` and `QPainleve.CyclePair.exists_ofToricFan`: packages a
  complete regular toric surface over a separably closed perfect field as a `CyclePair`.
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

omit [PerfectField F] in
/-- The canonical nodal cycle numbering of the reduced toric boundary induced by a positively
oriented cyclic numbering of the rays of a complete regular rank-two fan. -/
def nodalCycleNumberingOfCyclicRays [IsSepClosed F]
    [PrestableFamily ((Φ.boundaryIdealSheaf F).subscheme ↘ Spec (.of F))]
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    Scheme.NodalCycleNumbering (k := F) (X := (Φ.boundaryIdealSheaf F).subscheme) Empty.elim n :=
  let h := Φ.exists_toric_boundary_dualGraph_cycle F hΦ hc Empty.elim b u hu
  let e := Classical.choose h
  let o := Classical.choose (Classical.choose_spec h)
  let w := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  ⟨w, e, o, (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).1⟩

omit [PerfectField F] in
/-- The `j`-th numbered boundary component of `nodalCycleNumberingOfCyclicRays` is the normalized
ray component of `u j`. -/
@[simp]
theorem component_nodalCycleNumberingOfCyclicRays [IsSepClosed F]
    [PrestableFamily ((Φ.boundaryIdealSheaf F).subscheme ↘ Spec (.of F))]
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) (j : ZMod n) :
    (Φ.nodalCycleNumberingOfCyclicRays F hΦ hc b u hu).component j =
      Φ.boundaryNormalizationComponentEquiv F (u j) := by
  rw [Scheme.NodalCycleNumbering.component_apply]
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Φ.exists_toric_boundary_dualGraph_cycle F hΦ hc Empty.elim b u hu)))).2.1 j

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

namespace QPainleve.CyclePair

open TauCeti.Toric

variable (F : Type u) [Field F] [PerfectField F] [IsSepClosed F] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- Package a complete regular toric surface over a separably closed perfect field, together with
a positively oriented cyclic numbering of its rays, as a log Calabi–Yau `CyclePair`. -/
abbrev ofToricFan (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    [SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F))]
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) : CyclePair F n :=
  letI : Nonempty Φ.cones := hc.nonempty_cones
  letI : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    (hΦ.isLogCalabiYauPair_boundaryIdealSheaf F hc b).isProjectiveOver
  letI : IsProper (Φ.finiteFanSchemeToSpec F) := by
    rw [← Φ.finiteFanScheme_over F]
    infer_instance
  letI : PrestableFamily ((Φ.boundaryIdealSheaf F).subscheme ↘ Spec (.of F)) :=
    Φ.prestableFamily_boundary F hΦ hc (by simpa using Module.finrank_eq_card_basis b)
  CyclePair.ofIsLogCalabiYauPair (hΦ.isLogCalabiYauPair_boundaryIdealSheaf F hc b)
    (Φ.nodalCycleNumberingOfCyclicRays F hΦ hc b u hu)

/-- The `j`-th numbered boundary component of `CyclePair.ofToricFan` corresponds to the ray
`u j`. -/
@[simp]
theorem ofToricFan_component (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    [SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F))]
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) (j : ZMod n) :
    letI : PrestableFamily ((Φ.boundaryIdealSheaf F).subscheme ↘ Spec (.of F)) :=
      (ofToricFan F hΦ hc b u hu).prestable
    (ofToricFan F hΦ hc b u hu).cycle.component j =
      Φ.boundaryNormalizationComponentEquiv F (u j) :=
  letI : PrestableFamily ((Φ.boundaryIdealSheaf F).subscheme ↘ Spec (.of F)) :=
    (ofToricFan F hΦ hc b u hu).prestable
  Φ.component_nodalCycleNumberingOfCyclicRays F hΦ hc b u hu j

/-- Every complete regular toric surface over a separably closed perfect field packages as a
log Calabi–Yau `CyclePair` whose components are indexed by a cyclic ray numbering. -/
theorem exists_ofToricFan (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    [SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F))] :
    ∃ (n : ℕ) (_ : NeZero n) (P : CyclePair F n),
      P.surface = Φ.finiteFanScheme F := by
  obtain ⟨n, hn, u, hu⟩ := Fan.exists_cyclicRayNumbering b hΦ hc
  exact ⟨n, hn, ofToricFan F hΦ hc b u hu, rfl⟩

/-- The `j`-th numbered boundary prime divisor of `CyclePair.ofToricFan` is the ray generic point
of `u j`. -/
@[simp]
theorem ofToricFan_boundaryPrime (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    [SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F))]
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) (j : ZMod n) :
    (ofToricFan F hΦ hc b u hu).boundaryPrime j = Φ.rayGenericPoint F (u j) := by
  let : PrestableFamily ((Φ.boundaryIdealSheaf F).subscheme ↘ Spec (.of F)) :=
    (ofToricFan F hΦ hc b u hu).prestable
  apply Subtype.ext
  rw [NumberedSurfacePair.coe_boundaryPrime]
  exact Φ.subschemeι_componentGenericPoint_eq_rayBoundaryPoint F
    (ofToricFan F hΦ hc b u hu).cycle j (u j) (ofToricFan_component F hΦ hc b u hu j)

end QPainleve.CyclePair

namespace QPainleve.MarkedPair

open TauCeti.Toric

variable (F : Type u) [Field F] [PerfectField F] [IsSepClosed F] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- Package a complete regular toric surface over a separably closed perfect field, together with
a positively oriented cyclic numbering of its rays, as a `MarkedPair` marked by Tau Ceti's
combinatorial `RayCycle.classIntersectionForm`. -/
abbrev ofToricFan (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    [SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F))]
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    letI : Module.Free ℤ N := Module.Free.of_basis b
    let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
    MarkedPair F n ((Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).classIntersectionForm hN) :=
  letI : Nonempty Φ.cones := hc.nonempty_cones
  letI : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    (hΦ.isLogCalabiYauPair_boundaryIdealSheaf F hc b).isProjectiveOver
  { toNumberedSurfacePair := (CyclePair.ofToricFan F hΦ hc b u hu).toNumberedSurfacePair
    marking := Φ.rayCyclePicardIsometry F hΦ hc b u hu }

/-- Under the toric Picard marking of `MarkedPair.ofToricFan`, the `j`-th numbered boundary class
is Tau Ceti's combinatorial boundary class `RayCycle.rayDivisorClass j`. -/
@[simp]
theorem ofToricFan_boundaryClass (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    [SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F))]
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) (j : ZMod n) :
    (ofToricFan F hΦ hc b u hu).boundaryClass j =
      (Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).rayDivisorClass j := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    (hΦ.isLogCalabiYauPair_boundaryIdealSheaf F hc b).isProjectiveOver
  apply (ofToricFan F hΦ hc b u hu).picardMarking.injective
  rw [MarkedPair.picardMarking_boundaryClass, MarkedPair.picardMarking_apply]
  change Additive.ofMul (LineBundleClass.primeDivisorClass
      ((CyclePair.ofToricFan F hΦ hc b u hu).boundaryPrime j)) =
    Φ.rayCyclePicardIsometry F hΦ hc b u hu _
  rw [CyclePair.ofToricFan_boundaryPrime, Fan.rayCyclePicardIsometry_apply,
    Fan.rayCycleClassGroupEquivPicard_rayDivisorClass]
  rfl

end QPainleve.MarkedPair
