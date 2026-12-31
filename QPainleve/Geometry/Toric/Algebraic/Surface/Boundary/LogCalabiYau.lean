/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LogCalabiYau.Marked
public import QPainleve.AlgebraicGeometry.LogCalabiYau.ToricModel.Basic
public import QPainleve.Geometry.Toric.Algebraic.Surface.ProjectivePlane.Ray
public import QPainleve.Geometry.Toric.Algebraic.Fan.Rationality
public import QPainleve.Geometry.Toric.Algebraic.Surface.Subdivision.Projective
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Canonical
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.DualGraph
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Prestable
public import QPainleve.Geometry.Toric.Algebraic.Surface.CyclicOrder.RayCycle
public import QPainleve.Geometry.Toric.Algebraic.Surface.Hirzebruch.Construction
public import TauCeti.AlgebraicGeometry.LogCalabiYau.Basic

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
* `QPainleve.SurfacePair.ofToricFan` and `QPainleve.SurfacePair.hasToricPresentation_ofToricFan`:
  package a complete regular toric surface as a `SurfacePair` with a trivial toric presentation.
* `QPainleve.CyclePair.ofToricFan`, `QPainleve.CyclePair.exists_ofToricFan`, and
  `QPainleve.CyclePair.boundaryOrthogonal_ofToricFan_eq_bot`: package a complete regular toric
  surface as a log Calabi–Yau `CyclePair` whose boundary orthogonal complement is trivial.
* `QPainleve.MarkedPair.ofToricFan`: package a complete regular toric surface as a `MarkedPair`
  marked by Tau Ceti's combinatorial `RayCycle.classIntersectionForm`.
* `TauCeti.Toric.Fan.rayCycleClassGroupEquivPicard_anticanonicalClass_eq_canonical_inv` and
  `TauCeti.Toric.Fan.classIntersectionNumber_canonical_self`: identify Tau Ceti's combinatorial
  anticanonical class with `-K_X` and deduce `K_X² = ∑_j (2 + D_j²)`.
* `QPainleve.CyclePair.projectivePlane` and `QPainleve.CyclePair.hirzebruch`: concrete `CyclePair`
  models of `ℙ²` (with `K² = 9`) and every Hirzebruch surface `𝔽_k` (with `K² = 8`).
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

/-- Every complete regular toric surface pair trivially admits a toric presentation (with empty
blowup towers). -/
theorem hasToricPresentation_ofToricFan (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) [SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F))] :
    (ofToricFan F hΦ hc b).HasToricPresentation b i :=
  hasToricPresentation_of_toric_boundary b hΦ hc (Iso.refl _)
    (by simp [Fan.finiteFanScheme_over]) (by simp)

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

/-- On a complete regular toric surface, the boundary orthogonal complement `D^⊥ ⊆ Pic(X_Φ)` is
trivial, because divisor classes are uniquely determined by their intersection degrees with the
toric boundary components. -/
@[simp]
theorem boundaryOrthogonal_ofToricFan_eq_bot
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    [SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F))]
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    (ofToricFan F hΦ hc b u hu).boundaryOrthogonal = ⊥ := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    (hΦ.isLogCalabiYauPair_boundaryIdealSheaf F hc b).isProjectiveOver
  let : Module.Free ℤ N := Module.Free.of_basis b
  let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  let c := Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
  let e := Φ.rayCycleClassGroupEquivPicard F hΦ b u (fun j ↦ (hu j).1)
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  obtain ⟨H, rfl⟩ := e.surjective x
  have hdeg : c.classDegree hN H = 0 := by
    ext j
    rw [Pi.zero_apply, Φ.classDegree_eq_intersectionBilinForm F hΦ hc b u hu H j]
    have hxj := ((ofToricFan F hΦ hc b u hu).mem_boundaryOrthogonal_iff (e H)).mp hx j
    rw [ofToricFan_boundaryPrime] at hxj
    rw [(Chow.isSymm_intersectionBilinForm F (Φ.finiteFanScheme F)).eq]
    exact hxj
  have hH : H = 0 := c.classDegree_injective hN (hdeg.trans (map_zero _).symm)
  exact (congrArg e hH).trans (map_zero e)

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

namespace TauCeti.Toric.Fan

variable (F : Type u) [Field F] [PerfectField F] [IsSepClosed F] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- On a complete regular toric surface over a separably closed perfect field, Tau Ceti's
combinatorial anticanonical class `RayCycle.anticanonicalClass` maps to `-K_X = [𝒪_X(D)]`. -/
theorem rayCycleClassGroupEquivPicard_anticanonicalClass_eq_canonical_inv
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    [SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F))]
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    letI : Nonempty Φ.cones := hc.nonempty_cones
    Φ.rayCycleClassGroupEquivPicard F hΦ b u (fun j ↦ (hu j).1)
        (Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).anticanonicalClass =
      Additive.ofMul (LineBundleClass.mk (Scheme.canonicalBundle F (Φ.finiteFanScheme F) 2))⁻¹ := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    (hΦ.isLogCalabiYauPair_boundaryIdealSheaf F hc b).isProjectiveOver
  let M := MarkedPair.ofToricFan F hΦ hc b u hu
  have hsum : ∑ j : ZMod n, M.boundaryClass j =
      (Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).anticanonicalClass := by
    rw [RayCycle.anticanonicalClass_eq_sum_rayDivisorClass]
    exact Finset.sum_congr rfl fun j _ ↦ MarkedPair.ofToricFan_boundaryClass F hΦ hc b u hu j
  have hM := M.picardMarking_sum_boundaryClass
  rw [hsum, MarkedPair.picardMarking_apply] at hM
  have hcan := (CyclePair.ofToricFan F hΦ hc b u hu).boundaryLineBundleClass_eq_canonical_inv
  exact (Fan.rayCyclePicardIsometry_apply ..).symm.trans
    (hM.trans (congrArg Additive.ofMul hcan))

/-- **Anticanonical self-intersection formula for toric surfaces**:
`K_X² = ∑_j (2 - c_j) = ∑_j (2 + D_j²)`. -/
theorem classIntersectionNumber_canonical_self
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    [SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F))]
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    letI : Nonempty Φ.cones := hc.nonempty_cones
    letI : (Φ.finiteFanScheme F).IsProjectiveOver F :=
      (hΦ.isLogCalabiYauPair_boundaryIdealSheaf F hc b).isProjectiveOver
    Chow.classIntersectionNumber F (Φ.finiteFanScheme F)
        (LineBundleClass.mk (Scheme.canonicalBundle F (Φ.finiteFanScheme F) 2))
        (LineBundleClass.mk (Scheme.canonicalBundle F (Φ.finiteFanScheme F) 2)) =
      ∑ j : ZMod n, (2 + Φ.rayBoundarySelfIntersection F hΦ (u j)) := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    (hΦ.isLogCalabiYauPair_boundaryIdealSheaf F hc b).isProjectiveOver
  let := hΦ.uniqueFactorizationMonoid_stalk F
  let : Module.Free ℤ N := Module.Free.of_basis b
  have hdim : topologicalKrullDim (Φ.finiteFanScheme F) ≤ 2 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (Φ.finiteFanScheme F ↘ Spec (.of F)) (n := 2)).le
  rw [← Chow.classIntersectionNumber_inv_inv F hdim]
  have hK := Φ.rayCycleClassGroupEquivPicard_anticanonicalClass_eq_canonical_inv F hΦ hc b u hu
  have hpair := Φ.intersectionBilinForm_rayCycleClassGroupEquivPicard F hΦ hc b u hu
    (Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).anticanonicalClass
    (Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).anticanonicalClass
  dsimp only at hpair
  rw [hK, Chow.intersectionBilinForm_apply, toMul_ofMul,
    RayCycle.classIntersectionForm_anticanonicalClass_self] at hpair
  rw [hpair]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Φ.rayBoundarySelfIntersection_eq_neg_wallCoeff F hΦ hc b u hu j, sub_eq_add_neg]

section Examples

variable {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private def zmodThreeEquivOptionFinTwo : ZMod 3 ≃ Option (Fin 2) where
  toFun
    | 0 => some 0
    | 1 => some 1
    | 2 => none
  invFun
    | some 0 => 0
    | some 1 => 1
    | none => 2
  left_inv j := by fin_cases j <;> rfl
  right_inv o := by
    cases o with
    | none => rfl
    | some j => fin_cases j <;> rfl

/-- Positively oriented cyclic numbering of the three rays of `Fan.projectiveSpace b hi`:
`0 ↦ b 0`, `1 ↦ b 1`, `2 ↦ -b 0 - b 1`. -/
def projectivePlaneCyclicRays (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    ZMod 3 ≃ (projectiveSpace b hi).Ray :=
  zmodThreeEquivOptionFinTwo.trans (projectivePlaneRayEquiv b hi)

@[simp]
theorem primitiveGenerator_projectivePlaneCyclicRays_zero (b : Basis (Fin 2) ℤ N)
    (hi : IsIntegralLattice i) :
    (projectivePlaneCyclicRays b hi 0).primitiveGenerator = b 0 := by
  simp [projectivePlaneCyclicRays, zmodThreeEquivOptionFinTwo]

@[simp]
theorem primitiveGenerator_projectivePlaneCyclicRays_one (b : Basis (Fin 2) ℤ N)
    (hi : IsIntegralLattice i) :
    (projectivePlaneCyclicRays b hi 1).primitiveGenerator = b 1 := by
  simp [projectivePlaneCyclicRays, zmodThreeEquivOptionFinTwo]

@[simp]
theorem primitiveGenerator_projectivePlaneCyclicRays_two (b : Basis (Fin 2) ℤ N)
    (hi : IsIntegralLattice i) :
    (projectivePlaneCyclicRays b hi 2).primitiveGenerator = -b 0 - b 1 := by
  simp [projectivePlaneCyclicRays, zmodThreeEquivOptionFinTwo, Fin.sum_univ_two, sub_eq_add_neg,
    add_comm]

/-- Consecutive rays in `projectivePlaneCyclicRays` have determinant `1` and span a cone. -/
theorem projectivePlaneCyclicRays_spec (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (j : ZMod 3) :
    b.detDualEquiv (projectivePlaneCyclicRays b hi j).primitiveGenerator
        (projectivePlaneCyclicRays b hi (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : (projectiveSpace b hi).cones,
        (projectivePlaneCyclicRays b hi j).toCone ≤ σ ∧
        (projectivePlaneCyclicRays b hi (j + 1)).toCone ≤ σ := by
  have hne : projectivePlaneCyclicRays b hi j ≠ projectivePlaneCyclicRays b hi (j + 1) := by
    intro h
    have := (projectivePlaneCyclicRays b hi).injective h
    have h1 : (1 : ZMod 3) = 0 := by linear_combination -this
    exact (by decide : (1 : ZMod 3) ≠ 0) h1
  refine ⟨?_, exists_cone_projectivePlane_of_ray_ne b hi hne⟩
  have h10 : b.detDualEquiv (b 1) (b 0) = -1 := by
    rw [b.detDualEquiv_swap, b.detDualEquiv_apply_basis_zero_one]
  fin_cases j
  · change b.detDualEquiv (projectivePlaneCyclicRays b hi 0).primitiveGenerator
      (projectivePlaneCyclicRays b hi 1).primitiveGenerator = 1
    simp only [primitiveGenerator_projectivePlaneCyclicRays_zero,
      primitiveGenerator_projectivePlaneCyclicRays_one, b.detDualEquiv_apply_basis_zero_one]
  · change b.detDualEquiv (projectivePlaneCyclicRays b hi 1).primitiveGenerator
      (projectivePlaneCyclicRays b hi 2).primitiveGenerator = 1
    simp only [primitiveGenerator_projectivePlaneCyclicRays_one,
      primitiveGenerator_projectivePlaneCyclicRays_two, map_sub, map_neg,
      b.detDualEquiv_self, h10]
    ring
  · change b.detDualEquiv (projectivePlaneCyclicRays b hi 2).primitiveGenerator
      (projectivePlaneCyclicRays b hi 0).primitiveGenerator = 1
    simp only [primitiveGenerator_projectivePlaneCyclicRays_two,
      primitiveGenerator_projectivePlaneCyclicRays_zero, map_sub, map_neg,
      LinearMap.sub_apply, LinearMap.neg_apply, b.detDualEquiv_self, h10]
    ring

/-- Every toric boundary component of `ℙ²` has self-intersection `1`. -/
theorem projectivePlane_rayBoundarySelfIntersection (F : Type u) [Field F] [PerfectField F]
    [IsSepClosed F] (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    [SmoothOfRelativeDimension 2 ((projectiveSpace b hi).finiteFanScheme F ↘ Spec (.of F))]
    (j : ZMod 3) :
    letI : Nonempty (projectiveSpace b hi).cones := (isComplete_projectiveSpace b hi).nonempty_cones
    letI : ((projectiveSpace b hi).finiteFanScheme F).IsProjectiveOver F :=
      (projectiveSpace b hi).isProjectiveOver_finiteFanScheme_of_isComplete F
        (isRegular_projectiveSpace b hi) (isComplete_projectiveSpace b hi) b
    (projectiveSpace b hi).rayBoundarySelfIntersection F (isRegular_projectiveSpace b hi)
      (projectivePlaneCyclicRays b hi j) = 1 := by
  let : Nonempty (projectiveSpace b hi).cones := (isComplete_projectiveSpace b hi).nonempty_cones
  let : ((projectiveSpace b hi).finiteFanScheme F).IsProjectiveOver F :=
    (projectiveSpace b hi).isProjectiveOver_finiteFanScheme_of_isComplete F
      (isRegular_projectiveSpace b hi) (isComplete_projectiveSpace b hi) b
  rw [(projectiveSpace b hi).rayBoundarySelfIntersection_eq_neg_wallCoeff F
    (isRegular_projectiveSpace b hi) (isComplete_projectiveSpace b hi) b
    (projectivePlaneCyclicRays b hi) (projectivePlaneCyclicRays_spec b hi) j]
  have hrel :
      (projectivePlaneCyclicRays b hi (j - 1)).primitiveGenerator +
        (projectivePlaneCyclicRays b hi (j + 1)).primitiveGenerator =
          (-1 : ℤ) • (projectivePlaneCyclicRays b hi j).primitiveGenerator := by
    fin_cases j
    · change (projectivePlaneCyclicRays b hi 2).primitiveGenerator +
        (projectivePlaneCyclicRays b hi 1).primitiveGenerator =
        (-1 : ℤ) • (projectivePlaneCyclicRays b hi 0).primitiveGenerator
      simp only [primitiveGenerator_projectivePlaneCyclicRays_zero,
        primitiveGenerator_projectivePlaneCyclicRays_one,
        primitiveGenerator_projectivePlaneCyclicRays_two, neg_one_zsmul]
      abel
    · change (projectivePlaneCyclicRays b hi 0).primitiveGenerator +
        (projectivePlaneCyclicRays b hi 2).primitiveGenerator =
        (-1 : ℤ) • (projectivePlaneCyclicRays b hi 1).primitiveGenerator
      simp only [primitiveGenerator_projectivePlaneCyclicRays_zero,
        primitiveGenerator_projectivePlaneCyclicRays_one,
        primitiveGenerator_projectivePlaneCyclicRays_two, neg_one_zsmul]
      abel
    · change (projectivePlaneCyclicRays b hi 1).primitiveGenerator +
        (projectivePlaneCyclicRays b hi 0).primitiveGenerator =
        (-1 : ℤ) • (projectivePlaneCyclicRays b hi 2).primitiveGenerator
      simp only [primitiveGenerator_projectivePlaneCyclicRays_zero,
        primitiveGenerator_projectivePlaneCyclicRays_one,
        primitiveGenerator_projectivePlaneCyclicRays_two, neg_one_zsmul]
      abel
  have hwall : ((projectiveSpace b hi).rayCycleOfCyclicRays b (projectivePlaneCyclicRays b hi)
      (fun l ↦ (projectivePlaneCyclicRays_spec b hi l).1)).wallCoeff j = -1 :=
    (RayCycle.wallCoeff_unique _ j (by
      simpa only [rayCycleOfCyclicRays_apply, vadd_eq_add, add_comm (-1 : ZMod 3),
        add_comm (1 : ZMod 3), ← sub_eq_add_neg] using hrel)).symm
  rw [hwall, neg_neg]

/-- On `ℙ²`, the canonical self-intersection is `K_{ℙ²}² = 9`. -/
theorem projectivePlane_classIntersectionNumber_canonical_self (F : Type u) [Field F]
    [PerfectField F] [IsSepClosed F] (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    [SmoothOfRelativeDimension 2 ((projectiveSpace b hi).finiteFanScheme F ↘ Spec (.of F))] :
    letI : Nonempty (projectiveSpace b hi).cones := (isComplete_projectiveSpace b hi).nonempty_cones
    letI : ((projectiveSpace b hi).finiteFanScheme F).IsProjectiveOver F :=
      (projectiveSpace b hi).isProjectiveOver_finiteFanScheme_of_isComplete F
        (isRegular_projectiveSpace b hi) (isComplete_projectiveSpace b hi) b
    Chow.classIntersectionNumber F ((projectiveSpace b hi).finiteFanScheme F)
        (LineBundleClass.mk (Scheme.canonicalBundle F ((projectiveSpace b hi).finiteFanScheme F) 2))
        (LineBundleClass.mk
          (Scheme.canonicalBundle F ((projectiveSpace b hi).finiteFanScheme F) 2)) = 9 := by
  rw [(projectiveSpace b hi).classIntersectionNumber_canonical_self F
    (isRegular_projectiveSpace b hi) (isComplete_projectiveSpace b hi) b
    (projectivePlaneCyclicRays b hi) (projectivePlaneCyclicRays_spec b hi)]
  simp only [projectivePlane_rayBoundarySelfIntersection F b hi]
  decide

private def zmodFourToHirzebruchFin4 : ZMod 4 ≃ Fin 4 where
  toFun
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 2
  invFun
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 2
  left_inv j := by fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

/-- Positively oriented cyclic numbering of the four rays of Tau Ceti's Hirzebruch fan
`Fan.hirzebruch b k hi`: `0 ↦ b 0`, `1 ↦ b 1`, `2 ↦ -b 0 - k • b 1`, `3 ↦ -b 1`. -/
def hirzebruchCyclicRays (b : Basis (Fin 2) ℤ N) (k : ℤ) (hi : IsIntegralLattice i) :
    ZMod 4 ≃ (Fan.hirzebruch b k hi).Ray :=
  zmodFourToHirzebruchFin4.trans (hirzebruchRayEquiv b k hi)

@[simp]
theorem primitiveGenerator_hirzebruchCyclicRays_zero (b : Basis (Fin 2) ℤ N) (k : ℤ)
    (hi : IsIntegralLattice i) :
    (hirzebruchCyclicRays b k hi 0).primitiveGenerator = b 0 := by
  simp [hirzebruchCyclicRays, zmodFourToHirzebruchFin4]

@[simp]
theorem primitiveGenerator_hirzebruchCyclicRays_one (b : Basis (Fin 2) ℤ N) (k : ℤ)
    (hi : IsIntegralLattice i) :
    (hirzebruchCyclicRays b k hi 1).primitiveGenerator = b 1 := by
  simp [hirzebruchCyclicRays, zmodFourToHirzebruchFin4]

@[simp]
theorem primitiveGenerator_hirzebruchCyclicRays_two (b : Basis (Fin 2) ℤ N) (k : ℤ)
    (hi : IsIntegralLattice i) :
    (hirzebruchCyclicRays b k hi 2).primitiveGenerator = -b 0 - k • b 1 := by
  simp [hirzebruchCyclicRays, zmodFourToHirzebruchFin4]

@[simp]
theorem primitiveGenerator_hirzebruchCyclicRays_three (b : Basis (Fin 2) ℤ N) (k : ℤ)
    (hi : IsIntegralLattice i) :
    (hirzebruchCyclicRays b k hi 3).primitiveGenerator = -b 1 := by
  simp [hirzebruchCyclicRays, zmodFourToHirzebruchFin4]

/-- Consecutive rays in `hirzebruchCyclicRays` have determinant `1` and span a cone. -/
theorem hirzebruchCyclicRays_spec (b : Basis (Fin 2) ℤ N) (k : ℤ) (hi : IsIntegralLattice i)
    (j : ZMod 4) :
    b.detDualEquiv (hirzebruchCyclicRays b k hi j).primitiveGenerator
        (hirzebruchCyclicRays b k hi (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : (Fan.hirzebruch b k hi).cones,
        (hirzebruchCyclicRays b k hi j).toCone ≤ σ ∧
        (hirzebruchCyclicRays b k hi (j + 1)).toCone ≤ σ := by
  have mkCone (a c : Fin 4) (hadm : HirzebruchAdmissible {a, c}) :
      ∃ σ : (Fan.hirzebruch b k hi).cones,
        (hirzebruchRayEquiv b k hi a).toCone ≤ σ ∧
        (hirzebruchRayEquiv b k hi c).toCone ≤ σ := by
    refine ⟨⟨hirzebruchCone b k i {a, c}, (mem_hirzebruch_cones b k hi).mpr ⟨{a, c}, hadm, rfl⟩⟩,
      ?_, ?_⟩
    · change (hirzebruchRayEquiv b k hi a).toCone.val ≤ hirzebruchCone b k i {a, c}
      rw [hirzebruchRayEquiv_apply, hirzebruchRay_toCone_val]
      exact hirzebruchCone_mono b k (by simp)
    · change (hirzebruchRayEquiv b k hi c).toCone.val ≤ hirzebruchCone b k i {a, c}
      rw [hirzebruchRayEquiv_apply, hirzebruchRay_toCone_val]
      exact hirzebruchCone_mono b k (by simp)
  have h10 : b.detDualEquiv (b 1) (b 0) = -1 := by
    rw [b.detDualEquiv_swap, b.detDualEquiv_apply_basis_zero_one]
  fin_cases j
  · refine ⟨?_, mkCone 0 1 (by simp [hirzebruchAdmissible_iff])⟩
    change b.detDualEquiv (hirzebruchCyclicRays b k hi 0).primitiveGenerator
      (hirzebruchCyclicRays b k hi 1).primitiveGenerator = 1
    simp only [primitiveGenerator_hirzebruchCyclicRays_zero,
      primitiveGenerator_hirzebruchCyclicRays_one, b.detDualEquiv_apply_basis_zero_one]
  · refine ⟨?_, mkCone 1 3 (by simp [hirzebruchAdmissible_iff])⟩
    change b.detDualEquiv (hirzebruchCyclicRays b k hi 1).primitiveGenerator
      (hirzebruchCyclicRays b k hi 2).primitiveGenerator = 1
    simp only [primitiveGenerator_hirzebruchCyclicRays_one,
      primitiveGenerator_hirzebruchCyclicRays_two, map_sub, map_neg, map_zsmul,
      b.detDualEquiv_self, h10, smul_eq_mul]
    ring
  · refine ⟨?_, mkCone 3 2 (by simp [hirzebruchAdmissible_iff])⟩
    change b.detDualEquiv (hirzebruchCyclicRays b k hi 2).primitiveGenerator
      (hirzebruchCyclicRays b k hi 3).primitiveGenerator = 1
    simp only [primitiveGenerator_hirzebruchCyclicRays_two,
      primitiveGenerator_hirzebruchCyclicRays_three, map_sub, map_neg, map_zsmul,
      LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      b.detDualEquiv_self, b.detDualEquiv_apply_basis_zero_one, smul_eq_mul]
    ring
  · refine ⟨?_, mkCone 2 0 (by simp [hirzebruchAdmissible_iff])⟩
    change b.detDualEquiv (hirzebruchCyclicRays b k hi 3).primitiveGenerator
      (hirzebruchCyclicRays b k hi 0).primitiveGenerator = 1
    simp only [primitiveGenerator_hirzebruchCyclicRays_three,
      primitiveGenerator_hirzebruchCyclicRays_zero, map_neg, LinearMap.neg_apply, h10]
    ring

/-- On every Hirzebruch surface `𝔽_k`, the canonical self-intersection is `K_{𝔽_k}² = 8`. -/
theorem hirzebruch_classIntersectionNumber_canonical_self (F : Type u) [Field F] [PerfectField F]
    [IsSepClosed F] (b : Basis (Fin 2) ℤ N) (k : ℤ) (hi : IsIntegralLattice i)
    [SmoothOfRelativeDimension 2 ((Fan.hirzebruch b k hi).finiteFanScheme F ↘ Spec (.of F))] :
    letI : Nonempty (Fan.hirzebruch b k hi).cones :=
      (isComplete_hirzebruch b k hi).nonempty_cones
    letI : ((Fan.hirzebruch b k hi).finiteFanScheme F).IsProjectiveOver F :=
      (Fan.hirzebruch b k hi).isProjectiveOver_finiteFanScheme_of_isComplete F
        (isRegular_hirzebruch b k hi) (isComplete_hirzebruch b k hi) b
    Chow.classIntersectionNumber F ((Fan.hirzebruch b k hi).finiteFanScheme F)
        (LineBundleClass.mk
          (Scheme.canonicalBundle F ((Fan.hirzebruch b k hi).finiteFanScheme F) 2))
        (LineBundleClass.mk
          (Scheme.canonicalBundle F ((Fan.hirzebruch b k hi).finiteFanScheme F) 2)) = 8 := by
  let Φ := Fan.hirzebruch b k hi
  let : Nonempty Φ.cones := (isComplete_hirzebruch b k hi).nonempty_cones
  let : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete F
      (isRegular_hirzebruch b k hi) (isComplete_hirzebruch b k hi) b
  have hwall (j : ZMod 4) (c : ℤ)
      (hrel : (hirzebruchCyclicRays b k hi (j - 1)).primitiveGenerator +
        (hirzebruchCyclicRays b k hi (j + 1)).primitiveGenerator =
          c • (hirzebruchCyclicRays b k hi j).primitiveGenerator) :
      Φ.rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
        (hirzebruchCyclicRays b k hi j) = -c := by
    rw [Φ.rayBoundarySelfIntersection_eq_neg_wallCoeff F (isRegular_hirzebruch b k hi)
      (isComplete_hirzebruch b k hi) b (hirzebruchCyclicRays b k hi)
      (hirzebruchCyclicRays_spec b k hi) j]
    have hwall : (Φ.rayCycleOfCyclicRays b (hirzebruchCyclicRays b k hi)
        (fun l ↦ (hirzebruchCyclicRays_spec b k hi l).1)).wallCoeff j = c :=
      (RayCycle.wallCoeff_unique _ j (by
        simpa only [rayCycleOfCyclicRays_apply, vadd_eq_add, add_comm (-1 : ZMod 4),
          add_comm (1 : ZMod 4), ← sub_eq_add_neg] using hrel)).symm
    rw [hwall]
  have h0 : Φ.rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
      (hirzebruchCyclicRays b k hi 0) = 0 := by
    simpa using hwall 0 0 (by
      change (hirzebruchCyclicRays b k hi 3).primitiveGenerator +
        (hirzebruchCyclicRays b k hi 1).primitiveGenerator =
        (0 : ℤ) • (hirzebruchCyclicRays b k hi 0).primitiveGenerator
      simp)
  have h1 : Φ.rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
      (hirzebruchCyclicRays b k hi 1) = k := by
    simpa using hwall 1 (-k) (by
      change (hirzebruchCyclicRays b k hi 0).primitiveGenerator +
        (hirzebruchCyclicRays b k hi 2).primitiveGenerator =
        (-k) • (hirzebruchCyclicRays b k hi 1).primitiveGenerator
      simp only [primitiveGenerator_hirzebruchCyclicRays_zero,
        primitiveGenerator_hirzebruchCyclicRays_one,
        primitiveGenerator_hirzebruchCyclicRays_two, neg_smul]
      abel)
  have h2 : Φ.rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
      (hirzebruchCyclicRays b k hi 2) = 0 := by
    simpa using hwall 2 0 (by
      change (hirzebruchCyclicRays b k hi 1).primitiveGenerator +
        (hirzebruchCyclicRays b k hi 3).primitiveGenerator =
        (0 : ℤ) • (hirzebruchCyclicRays b k hi 2).primitiveGenerator
      simp)
  have h3 : Φ.rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
      (hirzebruchCyclicRays b k hi 3) = -k := by
    simpa using hwall 3 k (by
      change (hirzebruchCyclicRays b k hi 2).primitiveGenerator +
        (hirzebruchCyclicRays b k hi 0).primitiveGenerator =
        k • (hirzebruchCyclicRays b k hi 3).primitiveGenerator
      simp only [primitiveGenerator_hirzebruchCyclicRays_zero,
        primitiveGenerator_hirzebruchCyclicRays_two,
        primitiveGenerator_hirzebruchCyclicRays_three, smul_neg]
      abel)
  rw [Φ.classIntersectionNumber_canonical_self F (isRegular_hirzebruch b k hi)
    (isComplete_hirzebruch b k hi) b (hirzebruchCyclicRays b k hi)
    (hirzebruchCyclicRays_spec b k hi)]
  change (∑ j : Fin 4, (2 + Φ.rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
      (hirzebruchCyclicRays b k hi (j : ZMod 4)))) = 8
  rw [Fin.sum_univ_four]
  change (2 + Φ.rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
      (hirzebruchCyclicRays b k hi 0)) +
    (2 + Φ.rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
      (hirzebruchCyclicRays b k hi 1)) +
    (2 + Φ.rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
      (hirzebruchCyclicRays b k hi 2)) +
    (2 + Φ.rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
      (hirzebruchCyclicRays b k hi 3)) = 8
  rw [h0, h1, h2, h3]
  ring

end Examples

end TauCeti.Toric.Fan

namespace QPainleve.CyclePair

open TauCeti.Toric

variable (F : Type u) [Field F] [PerfectField F] [IsSepClosed F] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The projective plane `ℙ²` with its coordinate triangle as a log Calabi–Yau `CyclePair`. -/
abbrev projectivePlane (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    [SmoothOfRelativeDimension 2 ((Fan.projectiveSpace b hi).finiteFanScheme F ↘ Spec (.of F))] :
    CyclePair F 3 :=
  ofToricFan F (Fan.isRegular_projectiveSpace b hi) (Fan.isComplete_projectiveSpace b hi) b
    (Fan.projectivePlaneCyclicRays b hi) (Fan.projectivePlaneCyclicRays_spec b hi)

/-- The Hirzebruch surface `𝔽_k` with its four-component toric boundary as a log Calabi–Yau
`CyclePair`. -/
abbrev hirzebruch (b : Basis (Fin 2) ℤ N) (k : ℤ) (hi : IsIntegralLattice i)
    [SmoothOfRelativeDimension 2 ((Fan.hirzebruch b k hi).finiteFanScheme F ↘ Spec (.of F))] :
    CyclePair F 4 :=
  ofToricFan F (Fan.isRegular_hirzebruch b k hi) (Fan.isComplete_hirzebruch b k hi) b
    (Fan.hirzebruchCyclicRays b k hi) (Fan.hirzebruchCyclicRays_spec b k hi)

end QPainleve.CyclePair
