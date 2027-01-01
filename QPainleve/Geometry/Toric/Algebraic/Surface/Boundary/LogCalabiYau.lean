/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LogCalabiYau.Marked
public import QPainleve.AlgebraicGeometry.LogCalabiYau.Numerics
public import QPainleve.AlgebraicGeometry.LogCalabiYau.ToricModel.Basic
public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Fan.Basic
public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Rationality
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Canonical
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.DualGraph
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Prestable
public import QPainleve.Geometry.Toric.Algebraic.Surface.CyclicOrder.RayCycle
public import QPainleve.Geometry.Toric.Algebraic.Surface.Subdivision.Projective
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
* `TauCeti.Toric.Fan.prestableFamily_boundary_of_basis`: the toric boundary of a complete regular
  rank-two fan is a prestable curve over `F`.
* `TauCeti.Toric.Fan.nodalCycleNumberingOfCyclicRays`: the canonical nodal cycle numbering of a
  toric boundary from a positively oriented cyclic numbering of its rays.
* `QPainleve.SurfacePair.ofToricFan`, `QPainleve.SurfacePair.hasToricPresentation_ofToricFan`, and
  `QPainleve.SurfacePair.hasBoundaryComplexity_ofToricFan`:
  package a complete regular toric surface as a `SurfacePair` of boundary complexity `0` with a
  trivial toric presentation.
* `QPainleve.CyclePair.ofToricFan`, `QPainleve.CyclePair.exists_ofToricFan`,
  `QPainleve.CyclePair.boundaryOrthogonal_ofToricFan_eq_bot`,
  `QPainleve.CyclePair.isRootFree_ofToricFan`,
  `QPainleve.CyclePair.finrank_picard_ofToricFan_add_two`, and
  `QPainleve.CyclePair.finrank_picard_ofToricFan`: package a complete regular toric surface as a
  root-free log Calabi–Yau `CyclePair` with `D^⊥ = ⊥` and `rank Pic(X_Φ) = n - 2`.
* `QPainleve.MarkedPair.ofToricFan`: package a complete regular toric surface as a `MarkedPair`
  marked by Tau Ceti's combinatorial `RayCycle.classIntersectionForm`.
* `TauCeti.Toric.Fan.rayCycleClassGroupEquivPicard_anticanonicalClass_eq_canonical_inv` and
  `TauCeti.Toric.Fan.classIntersectionNumber_canonical_self`: identify Tau Ceti's combinatorial
  anticanonical class with `-K_X` and deduce `K_X² = ∑_j (2 + D_j²)`.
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
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N) :
    letI : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
      hΦ.smoothOfRelativeDimension_finiteFanScheme F b
    (Φ.boundaryIdealSheaf F).IsLogCalabiYauPair F 2 := by
  let : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
    hΦ.smoothOfRelativeDimension_finiteFanScheme F b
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
/-- The reduced toric boundary of a complete regular rank-two fan is a prestable curve over `F`. -/
theorem prestableFamily_boundary_of_basis
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N) :
    PrestableFamily ((Φ.boundaryIdealSheaf F).subscheme ↘ Spec (.of F)) := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b
  let : IsProper (Φ.finiteFanSchemeToSpec F) := by
    rw [← Φ.finiteFanScheme_over F]
    infer_instance
  exact Φ.prestableFamily_boundary F hΦ hc (by simpa using Module.finrank_eq_card_basis b)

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

omit [PerfectField F] in
/-- The `j`-th numbered boundary node of `nodalCycleNumberingOfCyclicRays` is the distinguished
point of the two-ray cone spanned by `u j` and `u (j + 1)`. -/
theorem node_nodalCycleNumberingOfCyclicRays [IsSepClosed F]
    [PrestableFamily ((Φ.boundaryIdealSheaf F).subscheme ↘ Spec (.of F))]
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) (j : ZMod n) :
    ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ ∧
      (Φ.boundaryIdealSheaf F).subschemeι
        ((Φ.boundaryIdealSheaf F).subscheme.dualGraphEdgeEquiv Empty.elim
          ((Φ.nodalCycleNumberingOfCyclicRays F hΦ hc b u hu).edge j)).val =
        Φ.distinguishedSection (R := F) σ (IsLocalRing.closedPoint F) := by
  obtain ⟨σ, h1, h2, h3⟩ := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Φ.exists_toric_boundary_dualGraph_cycle F hΦ hc Empty.elim b u hu)))).2.2 j
  exact ⟨σ.val, h1, h2, h3⟩

end TauCeti.Toric.Fan

namespace QPainleve.SurfacePair

open TauCeti.Toric

variable (F : Type u) [Field F] [PerfectField F] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- Package a complete regular toric surface together with its reduced toric boundary as a
`SurfacePair`. -/
abbrev ofToricFan (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N) :
    SurfacePair F :=
  letI : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
    hΦ.smoothOfRelativeDimension_finiteFanScheme F b
  SurfacePair.ofIsLogCalabiYauPair (hΦ.isLogCalabiYauPair_boundaryIdealSheaf F hc b)

/-- A complete regular toric surface with its reduced boundary is a log Calabi–Yau surface pair. -/
theorem isLogCalabiYau_ofToricFan (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N) :
    (ofToricFan F hΦ hc b).IsLogCalabiYau :=
  hΦ.isLogCalabiYauPair_boundaryIdealSheaf F hc b

/-- Every complete regular toric surface pair trivially admits a toric presentation (with empty
blowup towers). -/
theorem hasToricPresentation_ofToricFan (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) :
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
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) : CyclePair F n :=
  letI : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
    hΦ.smoothOfRelativeDimension_finiteFanScheme F b
  letI : Nonempty Φ.cones := hc.nonempty_cones
  letI : PrestableFamily ((Φ.boundaryIdealSheaf F).subscheme ↘ Spec (.of F)) :=
    Φ.prestableFamily_boundary_of_basis F hΦ hc b
  CyclePair.ofIsLogCalabiYauPair (hΦ.isLogCalabiYauPair_boundaryIdealSheaf F hc b)
    (Φ.nodalCycleNumberingOfCyclicRays F hΦ hc b u hu)

/-- The `j`-th numbered boundary component of `CyclePair.ofToricFan` corresponds to the ray
`u j`. -/
theorem ofToricFan_component (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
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
theorem exists_ofToricFan (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N) :
    ∃ (n : ℕ) (_ : NeZero n) (P : CyclePair F n),
      P.surface = Φ.finiteFanScheme F := by
  obtain ⟨n, hn, u, hu⟩ := Fan.exists_cyclicRayNumbering b hΦ hc
  exact ⟨n, hn, ofToricFan F hΦ hc b u hu, rfl⟩

/-- The `j`-th numbered boundary prime divisor of `CyclePair.ofToricFan` is the ray generic point
of `u j`. -/
@[simp]
theorem ofToricFan_boundaryPrime (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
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
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    (ofToricFan F hΦ hc b u hu).boundaryOrthogonal = ⊥ := by
  let : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
    hΦ.smoothOfRelativeDimension_finiteFanScheme F b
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

/-- Every prime curve on a complete regular toric surface meets the toric boundary. -/
theorem not_disjoint_boundary_ofToricFan
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    (q : CodimensionOnePoint (Φ.finiteFanScheme F)) :
    ¬ Disjoint (closure {(q : Φ.finiteFanScheme F)})
      ((Φ.boundaryIdealSheaf F).support : Set (Φ.finiteFanScheme F)) :=
  (ofToricFan F hΦ hc b u hu).not_disjoint_boundary_of_boundaryOrthogonal_eq_bot
    (boundaryOrthogonal_ofToricFan_eq_bot F hΦ hc b u hu) q

/-- Every complete regular toric surface cycle pair is root-free (contains no internal
`(-2)`-curves), since its boundary orthogonal complement is trivial. -/
theorem isRootFree_ofToricFan
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    (ofToricFan F hΦ hc b u hu).IsRootFree :=
  isRootFree_of_boundaryOrthogonal_eq_bot _
    (boundaryOrthogonal_ofToricFan_eq_bot F hΦ hc b u hu)

/-- The Picard rank of a complete regular toric surface with `n` boundary rays satisfies
`rank Pic(X_Φ) + 2 = n` over any separably closed perfect field. -/
theorem finrank_picard_ofToricFan_add_two
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    Module.finrank ℤ (Additive (LineBundleClass (ofToricFan F hΦ hc b u hu).surface)) + 2 = n := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : Module.Free ℤ N := Module.Free.of_basis b
  let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  let c := Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
  have hfin : Module.finrank ℤ (Additive (LineBundleClass (Φ.finiteFanScheme F))) + 2 = n := by
    rw [← (Φ.rayCycleClassGroupEquivPicard F hΦ b u (fun j ↦ (hu j).1)).finrank_eq]
    exact c.finrank_classGroup_add_two hN
  exact hfin

/-- The Picard rank of a complete regular toric surface with `n` boundary rays is `n - 2`. -/
theorem finrank_picard_ofToricFan
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    Module.finrank ℤ (Additive (LineBundleClass (ofToricFan F hΦ hc b u hu).surface)) = n - 2 := by
  have h := finrank_picard_ofToricFan_add_two F hΦ hc b u hu
  omega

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
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    letI : Module.Free ℤ N := Module.Free.of_basis b
    let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
    MarkedPair F n ((Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).classIntersectionForm hN) :=
  letI : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
    hΦ.smoothOfRelativeDimension_finiteFanScheme F b
  letI : Nonempty Φ.cones := hc.nonempty_cones
  letI : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    (hΦ.isLogCalabiYauPair_boundaryIdealSheaf F hc b).isProjectiveOver
  { toNumberedSurfacePair := (CyclePair.ofToricFan F hΦ hc b u hu).toNumberedSurfacePair
    marking := Φ.rayCyclePicardIsometry F hΦ hc b u hu }

/-- Under the toric Picard marking of `MarkedPair.ofToricFan`, the `j`-th numbered boundary class
is Tau Ceti's combinatorial boundary class `RayCycle.rayDivisorClass j`. -/
@[simp]
theorem ofToricFan_boundaryClass (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) (j : ZMod n) :
    (ofToricFan F hΦ hc b u hu).boundaryClass j =
      (Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).rayDivisorClass j := by
  let : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
    hΦ.smoothOfRelativeDimension_finiteFanScheme F b
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    (hΦ.isLogCalabiYauPair_boundaryIdealSheaf F hc b).isProjectiveOver
  apply (ofToricFan F hΦ hc b u hu).picardMarking.injective
  rw [MarkedPair.picardMarking_boundaryClass, MarkedPair.picardMarking_apply]
  have hprime : (ofToricFan F hΦ hc b u hu).boundaryPrime j = Φ.rayGenericPoint F (u j) :=
    CyclePair.ofToricFan_boundaryPrime F hΦ hc b u hu j
  have hmark : (ofToricFan F hΦ hc b u hu).marking
      ((Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).rayDivisorClass j) =
      Φ.rayCycleClassGroupEquivPicard F hΦ b u (fun j ↦ (hu j).1)
        ((Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).rayDivisorClass j) :=
    Φ.rayCyclePicardIsometry_apply F hΦ hc b u hu _
  rw [hprime, hmark, Φ.rayCycleClassGroupEquivPicard_rayDivisorClass]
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
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    letI : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
      hΦ.smoothOfRelativeDimension_finiteFanScheme F b
    letI : Nonempty Φ.cones := hc.nonempty_cones
    Φ.rayCycleClassGroupEquivPicard F hΦ b u (fun j ↦ (hu j).1)
        (Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).anticanonicalClass =
      Additive.ofMul (LineBundleClass.mk (Scheme.canonicalBundle F (Φ.finiteFanScheme F) 2))⁻¹ := by
  let : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
    hΦ.smoothOfRelativeDimension_finiteFanScheme F b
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
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    letI : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
      hΦ.smoothOfRelativeDimension_finiteFanScheme F b
    letI : Nonempty Φ.cones := hc.nonempty_cones
    letI : (Φ.finiteFanScheme F).IsProjectiveOver F :=
      (hΦ.isLogCalabiYauPair_boundaryIdealSheaf F hc b).isProjectiveOver
    Chow.classIntersectionNumber F (Φ.finiteFanScheme F)
        (LineBundleClass.mk (Scheme.canonicalBundle F (Φ.finiteFanScheme F) 2))
        (LineBundleClass.mk (Scheme.canonicalBundle F (Φ.finiteFanScheme F) 2)) =
      ∑ j : ZMod n, (2 + Φ.rayBoundarySelfIntersection F hΦ (u j)) := by
  let : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
    hΦ.smoothOfRelativeDimension_finiteFanScheme F b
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

end TauCeti.Toric.Fan

namespace QPainleve.CyclePair

open TauCeti.Toric

variable (F : Type u) [Field F] [PerfectField F] [IsSepClosed F] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- Every complete regular toric surface cycle pair has boundary complexity `0`. -/
theorem hasBoundaryComplexity_ofToricFan
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    (ofToricFan F hΦ hc b u hu).boundaryIdeal.HasBoundaryComplexity 0 := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : Module.Free ℤ N := Module.Free.of_basis b
  let rc := Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
  let : Module.Finite ℤ (ClassGroup rc.ray) := rc.finite_classGroup
  let e := Φ.rayCycleClassGroupEquivPicard F hΦ b u (fun j ↦ (hu j).1)
  let : Module.Finite ℤ (Additive (LineBundleClass (ofToricFan F hΦ hc b u hu).surface)) :=
    Module.Finite.equiv e
  rw [(ofToricFan F hΦ hc b u hu).boundaryIdeal.hasBoundaryComplexity_iff_of_finite
      (ofToricFan F hΦ hc b u hu).finite_boundaryPrimes,
    (ofToricFan F hΦ hc b u hu).ncard_boundaryPrimes]
  have hpic : (Module.finrank ℤ
      (Additive (LineBundleClass (ofToricFan F hΦ hc b u hu).surface)) : ℤ) + 2 = (n : ℤ) := by
    exact_mod_cast finrank_picard_ofToricFan_add_two F hΦ hc b u hu
  omega

/-- Every complete regular toric surface pair over a separably closed perfect field has boundary
complexity `0`. -/
theorem _root_.QPainleve.SurfacePair.hasBoundaryComplexity_ofToricFan
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N) :
    (SurfacePair.ofToricFan F hΦ hc b).boundaryIdeal.HasBoundaryComplexity 0 := by
  obtain ⟨_, _, u, hu⟩ := Fan.exists_cyclicRayNumbering b hΦ hc
  exact CyclePair.hasBoundaryComplexity_ofToricFan F hΦ hc b u hu

/-- On a complete regular toric surface cycle pair, the boundary self-intersection is
`D² = ∑_j (2 + D_j²)`. -/
theorem classIntersectionNumber_boundary_self_ofToricFan
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    letI : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
      hΦ.smoothOfRelativeDimension_finiteFanScheme F b
    letI : Nonempty Φ.cones := hc.nonempty_cones
    letI : (Φ.finiteFanScheme F).IsProjectiveOver F :=
      (hΦ.isLogCalabiYauPair_boundaryIdealSheaf F hc b).isProjectiveOver
    Chow.classIntersectionNumber F (ofToricFan F hΦ hc b u hu).surface
        (ofToricFan F hΦ hc b u hu).boundaryLineBundleClass
        (ofToricFan F hΦ hc b u hu).boundaryLineBundleClass =
      ∑ j : ZMod n, (2 + Φ.rayBoundarySelfIntersection F hΦ (u j)) := by
  rw [← (ofToricFan F hΦ hc b u hu).classIntersectionNumber_canonical_self]
  exact Φ.classIntersectionNumber_canonical_self F hΦ hc b u hu

end QPainleve.CyclePair
