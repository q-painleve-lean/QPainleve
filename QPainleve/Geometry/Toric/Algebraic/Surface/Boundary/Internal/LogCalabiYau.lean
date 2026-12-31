/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LogCalabiYau.ToricModel.BoundaryOrthogonal
public import QPainleve.AlgebraicGeometry.LogCalabiYau.ToricModel.Canonical
public import QPainleve.AlgebraicGeometry.LogCalabiYau.ToricModel.Recognition
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.LogCalabiYau
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Numbering.Prime
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.SelfIntersection
public import QPainleve.Geometry.Toric.Algebraic.Surface.InternalBlowup.Surface
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced

import QPainleve.AlgebraicGeometry.Blowup.Tower.Intersection
import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.Boundary.Degree
import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.StrictTransform

/-!
# Internal blow-ups of toric surfaces as log Calabi–Yau cycle pairs

Blowing up an ordered sequence of `r` smooth boundary points (infinitely near centers allowed) on a
complete regular toric surface `X_Φ` produces a log Calabi–Yau `CyclePair` equipped with a
canonical `ToricPresentation` (`nodalLength = 0`).

This file provides direct constructors and intersection-theoretic invariants for these non-toric
log Calabi–Yau surfaces. Period variation and surjectivity are developed in
`QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Internal.Period`.

## Main declarations

* `QPainleve.SurfacePair.ofInternalBlowup`,
  `QPainleve.SurfacePair.toricPresentationOfInternalBlowup`,
  `QPainleve.SurfacePair.boundaryIsoOfInternalBlowup`, and
  `QPainleve.SurfacePair.prestableFamily_ofInternalBlowup`.
* `QPainleve.CyclePair.ofInternalBlowup`,
  `QPainleve.CyclePair.boundaryIsoOfInternalBlowup`,
  `QPainleve.CyclePair.toricPresentationOfInternalBlowup`, and
  `QPainleve.CyclePair.ofInternalBlowup_boundaryPrime`.
* `QPainleve.CyclePair.finrank_picard_ofInternalBlowup_add_two`,
  `QPainleve.CyclePair.finrank_picard_ofInternalBlowup`, and
  `QPainleve.CyclePair.classIntersectionNumber_boundary_self_ofInternalBlowup`:
  `rank Pic(Y) + 2 = n + r` and `D² = 12 - n - r`.
* `QPainleve.CyclePair.hasBoundaryComplexity_ofInternalBlowup`,
  `QPainleve.CyclePair.classIntersectionNumber_ofInternalBlowup_boundaryPrime_self`,
  `QPainleve.CyclePair.classIntersectionNumber_ofInternalBlowup_boundary_boundaryPrime`,
  `QPainleve.CyclePair.isNefSquareZero_ofInternalBlowup_iff`,
  `QPainleve.CyclePair.exists_toric_pairIso_ofInternalBlowup_iff`,
  `QPainleve.CyclePair.not_exists_toric_pairIso_ofInternalBlowup`,
  `QPainleve.CyclePair.finrank_boundaryOrthogonal_ofInternalBlowup`,
  `QPainleve.CyclePair.boundaryOrthogonal_ofInternalBlowup_eq_bot`, and
  `QPainleve.CyclePair.isRootFree_ofInternalBlowup_of_le_one`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Module QPainleve
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.BlowupTower TauCeti.Toric
open Scheme.IdealSheafData
open scoped TensorProduct

universe u

namespace QPainleve.SurfacePair

variable (F : Type u) [Field F] [PerfectField F] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- Package the ordered internal blow-up of a complete regular toric surface along smooth boundary
centers `(s, c)` (infinitely near centers allowed) as a `SurfacePair`. -/
@[expose]
def ofInternalBlowup (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) : SurfacePair F :=
  let U := Φ.internalBlowupTower F b s c
  letI : U.1.Over (Spec (.of F)) := ⟨U.2.toTower.toBase ≫ (Φ.finiteFanScheme F ↘ Spec (.of F))⟩
  have hsurf :=
    Fan.isProjectiveOver_and_isIntegral_and_smoothOfRelativeDimension_internalBlowupTower
      F hΦ hc b s c
  letI : U.1.IsProjectiveOver F := hsurf.1
  letI : IsIntegral U.1 := hsurf.2.1
  letI : SmoothOfRelativeDimension 2 (U.1 ↘ Spec (.of F)) := hsurf.2.2
  SurfacePair.mk (k := F) U.1 U.2.boundaryι.ker

@[simp]
theorem ofInternalBlowup_surface (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) :
    (ofInternalBlowup F hΦ hc b s c).surface = (Φ.internalBlowupTower F b s c).1 :=
  (rfl)

@[simp]
theorem ofInternalBlowup_boundaryIdeal (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) :
    (ofInternalBlowup F hΦ hc b s c).boundaryIdeal =
      (Φ.internalBlowupTower F b s c).2.boundaryι.ker :=
  (rfl)

/-- The canonical toric presentation (`nodalLength = 0`, `iso = Iso.refl _`) of an ordered
internal blow-up of a complete regular toric surface. -/
abbrev toricPresentationOfInternalBlowup (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) :
    (ofInternalBlowup F hΦ hc b s c).boundaryIdeal.ToricPresentation
      ((ofInternalBlowup F hΦ hc b s c).surface ↘ Spec (.of F)) b i r where
  fan := Φ
  regular := hΦ
  complete := hc
  rays := s
  parameters := c
  nodalLength := 0
  surface := (Φ.internalBlowupTower F b s c).1
  tower := .nil
  isNodal := .nil
  iso := Iso.refl _
  iso_over := by
    have hover : 𝟙 _ ≫ (BlowupTower.nil (X := (ofInternalBlowup F hΦ hc b s c).surface)).toBase ≫
        ((ofInternalBlowup F hΦ hc b s c).surface ↘ Spec (.of F)) =
        (Φ.internalBlowupTower F b s c).2.toTower.toBase ≫ Φ.finiteFanSchemeToSpec F := by
      rw [Category.id_comp, BlowupTower.toBase_nil, Category.id_comp]
      exact congrArg (_ ≫ ·) (Φ.finiteFanScheme_over F)
    exact hover
  iso_boundary := by
    let U := Φ.internalBlowupTower F b s c
    let : Nonempty Φ.cones := hc.nonempty_cones
    have hred : IsReduced U.2.boundaryι.ker.subscheme :=
      isReduced_of_isOpenImmersion (asIso U.2.boundaryι.toImage).inv
    have hrad : U.2.boundaryι.ker.radical = U.2.boundaryι.ker :=
      (isReduced_subscheme_iff_radical_eq _).mp hred
    have hbd : (((ofInternalBlowup F hΦ hc b s c).boundaryIdeal.comap
        (BlowupTower.nil (X := (ofInternalBlowup F hΦ hc b s c).surface)).toBase).radical).comap
        (𝟙 _) = U.2.boundaryι.ker := by
      rw [BlowupTower.toBase_nil, comap_id, comap_id]
      exact hrad
    exact hbd

/-- Every ordered internal blow-up of a complete regular toric surface admits a toric presentation.
-/
theorem hasToricPresentation_ofInternalBlowup (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) :
    (ofInternalBlowup F hΦ hc b s c).HasToricPresentation b i :=
  (toricPresentationOfInternalBlowup F hΦ hc b s c).hasToricPresentation

/-- The canonical isomorphism identifying the original toric boundary of `X_Φ` with the strict
boundary of `SurfacePair.ofInternalBlowup`. -/
def boundaryIsoOfInternalBlowup (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) :
    (Φ.boundaryIdealSheaf F).subscheme ≅ (ofInternalBlowup F hΦ hc b s c).boundary :=
  letI : Nonempty Φ.cones := hc.nonempty_cones
  let e : (Φ.boundaryIdealSheaf F).subscheme ≅
      (Φ.internalBlowupTower F b s c).2.boundaryι.ker.subscheme :=
    asIso (Φ.internalBlowupTower F b s c).2.boundaryι.toImage
  e

@[reassoc (attr := simp)]
theorem boundaryIsoOfInternalBlowup_hom_comp (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) :
    (boundaryIsoOfInternalBlowup F hΦ hc b s c).hom ≫
      (ofInternalBlowup F hΦ hc b s c).boundaryι =
      (Φ.internalBlowupTower F b s c).2.boundaryι := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  exact Scheme.Hom.toImage_imageι (Φ.internalBlowupTower F b s c).2.boundaryι

instance isOver_boundaryIsoOfInternalBlowup_hom (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) :
    (boundaryIsoOfInternalBlowup F hΦ hc b s c).hom.IsOver (Spec (.of F)) := ⟨by
  rw [(ofInternalBlowup F hΦ hc b s c).boundaryIdeal.over_eq_subschemeι_comp,
    (Φ.boundaryIdealSheaf F).over_eq_subschemeι_comp,
    boundaryIsoOfInternalBlowup_hom_comp_assoc]
  exact (Φ.internalBlowupTower F b s c).2.boundaryι_toBase_assoc
    ((Φ.finiteFanScheme F) ↘ Spec (.of F))⟩

/-- The strict boundary of an ordered internal blow-up of a complete regular toric surface is a
prestable curve over `F`. -/
theorem prestableFamily_ofInternalBlowup (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) :
    PrestableFamily ((ofInternalBlowup F hΦ hc b s c).boundary ↘ Spec (.of F)) := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b
  let : IsProper (Φ.finiteFanSchemeToSpec F) := by
    rw [← Φ.finiteFanScheme_over F]
    infer_instance
  let : PrestableFamily ((Φ.boundaryIdealSheaf F).subscheme ↘ Spec (.of F)) :=
    Φ.prestableFamily_boundary F hΦ hc (by simpa using Module.finrank_eq_card_basis b)
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @PrestableFamily)
    (boundaryIsoOfInternalBlowup F hΦ hc b s c).hom _).mp (by rw [comp_over]; infer_instance)

end QPainleve.SurfacePair

namespace QPainleve.CyclePair

variable (F : Type u) [Field F] [PerfectField F] [IsSepClosed F] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- Package the ordered internal blow-up of a complete regular toric surface along smooth boundary
centers `(s, c)`, with a positively oriented cyclic ray numbering `u`, as a log Calabi–Yau
`CyclePair`. -/
@[expose]
def ofInternalBlowup (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) : CyclePair F n :=
  let P := SurfacePair.ofInternalBlowup F hΦ hc b s c
  letI : Nonempty Φ.cones := hc.nonempty_cones
  letI : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b
  letI : IsProper (Φ.finiteFanSchemeToSpec F) := by
    rw [← Φ.finiteFanScheme_over F]
    infer_instance
  letI : PrestableFamily ((Φ.boundaryIdealSheaf F).subscheme ↘ Spec (.of F)) :=
    Φ.prestableFamily_boundary F hΦ hc (by simpa using Module.finrank_eq_card_basis b)
  let e := SurfacePair.boundaryIsoOfInternalBlowup F hΦ hc b s c
  letI : PrestableFamily (P.boundary ↘ Spec (.of F)) :=
    SurfacePair.prestableFamily_ofInternalBlowup F hΦ hc b s c
  let B := Φ.nodalCycleNumberingOfCyclicRays F hΦ hc b u hu
  let A := e.mapNodalCycleNumbering B (q := fun x : Empty ↦ x.elim)
  let hpres := SurfacePair.hasToricPresentation_ofInternalBlowup F hΦ hc b s c
  { toSurfacePair := P
    cycle := A
    rational := P.isRationalOver_of_hasToricPresentation hpres
    anticanonical := P.canonicalClass_of_hasToricPresentation hpres }

/-- The canonical isomorphism identifying the original toric boundary of `X_Φ` with the strict
boundary of `CyclePair.ofInternalBlowup`. -/
def boundaryIsoOfInternalBlowup (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) :
    (Φ.boundaryIdealSheaf F).subscheme ≅ (ofInternalBlowup F hΦ hc b u hu s c).boundary :=
  SurfacePair.boundaryIsoOfInternalBlowup F hΦ hc b s c

@[reassoc (attr := simp)]
theorem boundaryIsoOfInternalBlowup_hom_comp (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) :
    (boundaryIsoOfInternalBlowup F hΦ hc b u hu s c).hom ≫
      (ofInternalBlowup F hΦ hc b u hu s c).boundaryι =
      (Φ.internalBlowupTower F b s c).2.boundaryι :=
  SurfacePair.boundaryIsoOfInternalBlowup_hom_comp F hΦ hc b s c

instance isOver_boundaryIsoOfInternalBlowup_hom (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) :
    (boundaryIsoOfInternalBlowup F hΦ hc b u hu s c).hom.IsOver (Spec (.of F)) :=
  SurfacePair.isOver_boundaryIsoOfInternalBlowup_hom F hΦ hc b s c

/-- `boundaryIsoOfInternalBlowup` preserves the oriented cycle numbering
(`boundaryCycleAction = 1`). -/
@[simp]
theorem boundaryCycleAction_boundaryIsoOfInternalBlowup (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) :
    letI : Nonempty Φ.cones := hc.nonempty_cones
    letI : (Φ.finiteFanScheme F).IsProjectiveOver F :=
      Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b
    letI : IsProper (Φ.finiteFanSchemeToSpec F) := by
      rw [← Φ.finiteFanScheme_over F]
      infer_instance
    letI : PrestableFamily ((Φ.boundaryIdealSheaf F).subscheme ↘ Spec (.of F)) :=
      Φ.prestableFamily_boundary F hΦ hc (by simpa using Module.finrank_eq_card_basis b)
    (boundaryIsoOfInternalBlowup F hΦ hc b u hu s c).boundaryCycleAction
      (Φ.nodalCycleNumberingOfCyclicRays F hΦ hc b u hu)
      (ofInternalBlowup F hΦ hc b u hu s c).cycle = 1 := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b
  let : IsProper (Φ.finiteFanSchemeToSpec F) := by
    rw [← Φ.finiteFanScheme_over F]
    infer_instance
  let : PrestableFamily ((Φ.boundaryIdealSheaf F).subscheme ↘ Spec (.of F)) :=
    Φ.prestableFamily_boundary F hΦ hc (by simpa using Module.finrank_eq_card_basis b)
  let B := Φ.nodalCycleNumberingOfCyclicRays F hΦ hc b u hu
  exact (boundaryIsoOfInternalBlowup F hΦ hc b u hu s c).boundaryCycleAction_mapNodalCycleNumbering
    B

@[simp]
theorem ofInternalBlowup_toSurfacePair (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) :
    (ofInternalBlowup F hΦ hc b u hu s c).toSurfacePair =
      SurfacePair.ofInternalBlowup F hΦ hc b s c :=
  (rfl)

/-- The canonical toric presentation (`nodalLength = 0`, `iso = Iso.refl _`) of
`CyclePair.ofInternalBlowup`. -/
abbrev toricPresentationOfInternalBlowup (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) :
    (ofInternalBlowup F hΦ hc b u hu s c).boundaryIdeal.ToricPresentation
      ((ofInternalBlowup F hΦ hc b u hu s c).surface ↘ Spec (.of F)) b i r :=
  SurfacePair.toricPresentationOfInternalBlowup F hΦ hc b s c

/-- The `j`-th numbered boundary prime divisor of `CyclePair.ofInternalBlowup` is the strict
transform of the toric boundary component of ray `u j`. -/
@[simp]
theorem ofInternalBlowup_boundaryPrime (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) (j : ZMod n) :
    letI : Nonempty Φ.cones := hc.nonempty_cones
    (ofInternalBlowup F hΦ hc b u hu s c).boundaryPrime j =
      ((Φ.internalBlowupTower F b s c).2.boundaryι.ker).boundaryPrimeEmbedding
        (Fan.internalBlowupBoundaryPrimeEquiv F hΦ b s c (u j)) := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b
  let : IsProper (Φ.finiteFanSchemeToSpec F) := by
    rw [← Φ.finiteFanScheme_over F]
    infer_instance
  let : PrestableFamily ((Φ.boundaryIdealSheaf F).subscheme ↘ Spec (.of F)) :=
    Φ.prestableFamily_boundary F hΦ hc (by simpa using Module.finrank_eq_card_basis b)
  let B := Φ.nodalCycleNumberingOfCyclicRays F hΦ hc b u hu
  let e := boundaryIsoOfInternalBlowup F hΦ hc b u hu s c
  have hgen := e.apply_componentGenericPoint B (ofInternalBlowup F hΦ hc b u hu s c).cycle j
  rw [boundaryCycleAction_boundaryIsoOfInternalBlowup, map_one, Equiv.Perm.one_apply] at hgen
  apply Subtype.ext
  rw [NumberedSurfacePair.coe_boundaryPrime, coe_boundaryPrimeEmbedding, ← hgen,
    ← Scheme.Hom.comp_apply, boundaryIsoOfInternalBlowup_hom_comp,
    Scheme.NodalCycleNumbering.componentGenericPoint_def,
    Φ.component_nodalCycleNumberingOfCyclicRays F hΦ hc b u hu j,
    Fan.internalBlowupBoundaryPrime_val F]
  rfl

/-- The Picard rank of an `r`-point internal blow-up of a complete regular toric surface with `n`
boundary rays satisfies `rank Pic(Y) + 2 = n + r`. -/
theorem finrank_picard_ofInternalBlowup_add_two (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) :
    Module.finrank ℤ
        (Additive (LineBundleClass (ofInternalBlowup F hΦ hc b u hu s c).surface)) + 2 =
      n + r := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : Module.Free ℤ N := Module.Free.of_basis b
  let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  let rc := Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
  let : Module.Free ℤ (ClassGroup rc.ray) := rc.free_classGroup hN
  let : Module.Finite ℤ (ClassGroup rc.ray) := rc.finite_classGroup
  let e₁ := Φ.rayCycleClassGroupEquivPicard F hΦ b u (fun j ↦ (hu j).1)
  let e₂ := Fan.internalBlowupPicardMarking F b s c hΦ
  let : Module.Free ℤ (Additive (LineBundleClass (Φ.finiteFanScheme F))) :=
    Module.Free.of_equiv e₁
  let : Module.Finite ℤ (Additive (LineBundleClass (Φ.finiteFanScheme F))) :=
    Module.Finite.equiv e₁
  have hpic : Module.finrank ℤ (Additive (LineBundleClass (Φ.finiteFanScheme F))) + 2 = n :=
    finrank_picard_ofToricFan_add_two F hΦ hc b u hu
  rw [show (ofInternalBlowup F hΦ hc b u hu s c).surface = (Φ.internalBlowupTower F b s c).1
    from rfl, ← e₂.finrank_eq, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
    add_right_comm, hpic]

/-- The Picard rank of an `r`-point internal blow-up of a complete regular toric surface with `n`
boundary rays is `n + r - 2`. -/
theorem finrank_picard_ofInternalBlowup (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) :
    Module.finrank ℤ
        (Additive (LineBundleClass (ofInternalBlowup F hΦ hc b u hu s c).surface)) =
      n + r - 2 := by
  have h := finrank_picard_ofInternalBlowup_add_two F hΦ hc b u hu s c
  omega

end QPainleve.CyclePair

namespace QPainleve.CyclePair

section AlgClosed

variable (F : Type) [Field F] [IsAlgClosed F] {N V : Type}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- On an `r`-point ordered internal blow-up of a complete regular toric surface with `n` boundary
rays, the boundary self-intersection is `D² = 12 - n - r` (equivalently `12 - D² - n = r`, the
boundary complexity). -/
theorem classIntersectionNumber_boundary_self_ofInternalBlowup (hΦ : Φ.IsRegular)
    (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) :
    Chow.classIntersectionNumber F (ofInternalBlowup F hΦ hc b u hu s c).surface
        (ofInternalBlowup F hΦ hc b u hu s c).boundaryLineBundleClass
        (ofInternalBlowup F hΦ hc b u hu s c).boundaryLineBundleClass =
      12 - (n : ℤ) - (r : ℤ) := by
  have hnoether := (ofInternalBlowup F hΦ hc b u hu s c).finrank_picard_add_boundary_self
  have hpic : (Module.finrank ℤ
      (Additive (LineBundleClass (ofInternalBlowup F hΦ hc b u hu s c).surface)) : ℤ) + 2 =
      (n : ℤ) + (r : ℤ) := by
    exact_mod_cast finrank_picard_ofInternalBlowup_add_two F hΦ hc b u hu s c
  omega

/-- An `r`-point ordered internal blow-up of a complete regular toric surface has boundary
complexity `r`. -/
theorem hasBoundaryComplexity_ofInternalBlowup (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) :
    (ofInternalBlowup F hΦ hc b u hu s c).boundaryIdeal.HasBoundaryComplexity r :=
  (ofInternalBlowup F hΦ hc b u hu s c).hasBoundaryComplexity_of_toricPresentation
    (toricPresentationOfInternalBlowup F hΦ hc b u hu s c)

/-- An ordered `r`-point internal blow-up of a complete regular toric surface is isomorphic as a
surface pair to a complete regular toric surface if and only if `r = 0`. -/
theorem exists_toric_pairIso_ofInternalBlowup_iff [NeZero (2 : F)] (hΦ : Φ.IsRegular)
    (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ)
    {N' V' : Type} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V']
    {i' : N' →+ V'} (b' : Basis (Fin 2) ℤ N') (hi' : IsIntegralLattice i') :
    (∃ (Ψ : Fan i') (hΨ : Ψ.IsRegular) (hcΨ : Ψ.IsComplete),
      Nonempty ((SurfacePair.ofToricFan F hΨ hcΨ b').pair ≅
        (ofInternalBlowup F hΦ hc b u hu s c).pair)) ↔ r = 0 := by
  rw [(ofInternalBlowup F hΦ hc b u hu s c).exists_toric_pairIso_iff_hasBoundaryComplexity_zero
    b' hi']
  constructor
  · intro h0
    have heq : (0 : ℤ) = r :=
      h0.unique (hasBoundaryComplexity_ofInternalBlowup F hΦ hc b u hu s c)
    omega
  · rintro rfl
    exact hasBoundaryComplexity_ofInternalBlowup F hΦ hc b u hu s c

/-- Every nontrivial ordered internal blow-up (`r ≠ 0`) of a complete regular toric surface is
strictly non-toric: it is not isomorphic as a surface pair to any complete regular toric surface
over `F` (in any characteristic). -/
theorem not_exists_toric_pairIso_ofInternalBlowup (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (hr : r ≠ 0) (s : Fin r → Φ.Ray) (c : Fin r → Fˣ)
    {N' V' : Type} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V']
    {i' : N' →+ V'} (b' : Basis (Fin 2) ℤ N') :
    ¬ ∃ (Ψ : Fan i') (hΨ : Ψ.IsRegular) (hcΨ : Ψ.IsComplete),
      Nonempty ((SurfacePair.ofToricFan F hΨ hcΨ b').pair ≅
        (ofInternalBlowup F hΦ hc b u hu s c).pair) := by
  rintro ⟨Ψ, hΨ, hcΨ, ⟨f⟩⟩
  have htoric := SurfacePair.hasBoundaryComplexity_ofToricFan F hΨ hcΨ b'
  rw [← SurfacePair.comap_boundaryIdeal_surfaceIso f,
    (ofInternalBlowup F hΦ hc b u hu s c).boundaryIdeal.hasBoundaryComplexity_comap_iso
      (SurfacePair.surfaceIso f)] at htoric
  have hcomp := hasBoundaryComplexity_ofInternalBlowup F hΦ hc b u hu s c
  have heq : (0 : ℤ) = r := htoric.unique hcomp
  exact hr (by omega)

/-- If the center rays of an `r`-point internal blow-up span `ℚ ⊗[ℤ] N`, then its boundary
orthogonal complement `D^⊥ ⊆ Pic(Y)` has rank `r - 2`. -/
theorem finrank_boundaryOrthogonal_ofInternalBlowup (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ)
    (hspan : Submodule.span ℚ
      (Set.range fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] (s j).primitiveGenerator) = ⊤) :
    Module.finrank ℤ (ofInternalBlowup F hΦ hc b u hu s c).boundaryOrthogonal = r - 2 :=
  (ofInternalBlowup F hΦ hc b u hu s c).finrank_boundaryOrthogonal_of_toricPresentation
    (toricPresentationOfInternalBlowup F hΦ hc b u hu s c) hspan

/-- An internal blow-up of a complete regular toric surface at at most one point (`r ≤ 1`) has
trivial boundary orthogonal complement `D^⊥ = ⊥`. -/
@[simp]
theorem boundaryOrthogonal_ofInternalBlowup_eq_bot (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) (hr : r ≤ 1) :
    (ofInternalBlowup F hΦ hc b u hu s c).boundaryOrthogonal = ⊥ :=
  (ofInternalBlowup F hΦ hc b u hu s c).boundaryOrthogonal_eq_bot_of_toricPresentation_le_one
    (toricPresentationOfInternalBlowup F hΦ hc b u hu s c) hr

/-- An internal blow-up of a complete regular toric surface at at most one point (`r ≤ 1`) is
root-free (contains no internal `(-2)`-curves). -/
theorem isRootFree_ofInternalBlowup_of_le_one (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) (hr : r ≤ 1) :
    (ofInternalBlowup F hΦ hc b u hu s c).IsRootFree :=
  (ofInternalBlowup F hΦ hc b u hu s c).isRootFree_of_toricPresentation_le_one
    (toricPresentationOfInternalBlowup F hΦ hc b u hu s c) hr

private theorem picardHom_markedBoundaryMap_single_eq_ofInternalBlowup (hΦ : Φ.IsRegular)
    (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) (j : ZMod n) :
    letI : Nonempty Φ.cones := hc.nonempty_cones
    letI : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
      hΦ.smoothOfRelativeDimension_finiteFanScheme F b
    letI : (Φ.finiteFanScheme F).IsProjectiveOver F :=
      Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b
    letI : IsNoetherian (Φ.finiteFanScheme F) :=
      isNoetherian_of_finiteType (Φ.finiteFanScheme F ↘ Spec (.of F))
    (Φ.internalBlowupTower F b s c).2.toTower.picardHom
        (Fan.markedBoundaryMap F hΦ s (Pi.single (u j) 1)) =
      Additive.ofMul (LineBundleClass.primeDivisorClass
        ((ofInternalBlowup F hΦ hc b u hu s c).boundaryPrime j)) := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
    hΦ.smoothOfRelativeDimension_finiteFanScheme F b
  let : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b
  let : IsNoetherian (Φ.finiteFanScheme F) :=
    isNoetherian_of_finiteType (Φ.finiteFanScheme F ↘ Spec (.of F))
  rw [ofInternalBlowup_boundaryPrime F hΦ hc b u hu s c j]
  have hsub : ((Φ.internalBlowupTower F b s c).2.boundaryι.ker).boundaryPrimeEmbedding
      (Fan.internalBlowupBoundaryPrimeEquiv F hΦ b s c (u j)) =
      ⟨(Fan.internalBlowupBoundaryPrimeEquiv F hΦ b s c (u j)).val,
        (mem_boundaryPrimes.mp
          (Fan.internalBlowupBoundaryPrimeEquiv F hΦ b s c (u j)).property).2⟩ :=
    Subtype.ext (coe_boundaryPrimeEmbedding _ _)
  rw [hsub]
  exact Φ.picardHom_markedBoundaryMap_single_eq_primeDivisorClass F hΦ b s c (u j)

open Classical in
/-- **Component self-intersection under internal blow-up.** On an `r`-point ordered
internal blow-up of a complete regular toric surface, the `j`-th strict-transform boundary
component has self-intersection `D_j² = D'_{u(j)}² - #{t : s t = u j}`. -/
theorem classIntersectionNumber_ofInternalBlowup_boundaryPrime_self (hΦ : Φ.IsRegular)
    (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) (j : ZMod n) :
    letI : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
      hΦ.smoothOfRelativeDimension_finiteFanScheme F b
    letI : Nonempty Φ.cones := hc.nonempty_cones
    letI : (Φ.finiteFanScheme F).IsProjectiveOver F :=
      Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b
    Chow.classIntersectionNumber F (ofInternalBlowup F hΦ hc b u hu s c).surface
        (LineBundleClass.primeDivisorClass
          ((ofInternalBlowup F hΦ hc b u hu s c).boundaryPrime j))
        (LineBundleClass.primeDivisorClass
          ((ofInternalBlowup F hΦ hc b u hu s c).boundaryPrime j)) =
      Φ.rayBoundarySelfIntersection F hΦ (u j) -
        (Finset.univ.filter fun t ↦ s t = u j).card := by
  let : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
    hΦ.smoothOfRelativeDimension_finiteFanScheme F b
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b
  let : IsNoetherian (Φ.finiteFanScheme F) :=
    isNoetherian_of_finiteType (Φ.finiteFanScheme F ↘ Spec (.of F))
  let hU : IsClosedPointTower (Φ.finiteFanScheme F) (Φ.internalBlowupTower F b s c).2.toTower :=
    Φ.isClosedPointTower_internalBlowupTower F b s c
  have hcl := picardHom_markedBoundaryMap_single_eq_ofInternalBlowup F hΦ hc b u hu s c j
  have hpair := (hU.picardMarkingIsometry F).map_app
    (Fan.markedBoundaryMap F hΦ s (Pi.single (u j) 1))
    (Fan.markedBoundaryMap F hΦ s (Pi.single (u j) 1))
  rw [hU.picardMarkingIsometry_apply F, hcl] at hpair
  have hdeg := Φ.markedBoundaryMap_single_pairing_markedBoundaryMap F hΦ hc b u s hu
    (Pi.single (u j) 1) j
  have hne_succ : u (j + 1) ≠ u j := by
    intro h
    have hdet := (hu j).1
    rw [h, b.detDualEquiv_self] at hdet
    exact zero_ne_one hdet
  have hne_pred : u (j - 1) ≠ u j := by
    intro h
    have hdet := (hu (j - 1)).1
    rw [sub_add_cancel, h, b.detDualEquiv_self] at hdet
    exact zero_ne_one hdet
  have hval :=
    (Chow.intersectionBilinForm_apply F
      (ofInternalBlowup F hΦ hc b u hu s c).surface _ _).symm.trans
      (hpair.trans hdeg)
  simp only [toMul_ofMul, Pi.single_eq_same, Pi.single_eq_of_ne hne_pred,
    Pi.single_eq_of_ne hne_succ] at hval
  rw [hval]
  ring

open Classical in
/-- **Total boundary degree on each component of an internal blow-up.** On an `r`-point ordered
internal blow-up of a complete regular toric surface,
`D · D_j = 2 + D'_{u(j)}² - #{t : s t = u j}`. -/
theorem classIntersectionNumber_ofInternalBlowup_boundary_boundaryPrime (hΦ : Φ.IsRegular)
    (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) (j : ZMod n) :
    letI : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
      hΦ.smoothOfRelativeDimension_finiteFanScheme F b
    letI : Nonempty Φ.cones := hc.nonempty_cones
    letI : (Φ.finiteFanScheme F).IsProjectiveOver F :=
      Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b
    Chow.classIntersectionNumber F (ofInternalBlowup F hΦ hc b u hu s c).surface
        (ofInternalBlowup F hΦ hc b u hu s c).boundaryLineBundleClass
        (LineBundleClass.primeDivisorClass
          ((ofInternalBlowup F hΦ hc b u hu s c).boundaryPrime j)) =
      2 + Φ.rayBoundarySelfIntersection F hΦ (u j) -
        (Finset.univ.filter fun t ↦ s t = u j).card := by
  let : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
    hΦ.smoothOfRelativeDimension_finiteFanScheme F b
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b
  let : IsNoetherian (Φ.finiteFanScheme F) :=
    isNoetherian_of_finiteType (Φ.finiteFanScheme F ↘ Spec (.of F))
  let : Fintype Φ.Ray := Fintype.ofEquiv (ZMod n) u
  let hU : IsClosedPointTower (Φ.finiteFanScheme F) (Φ.internalBlowupTower F b s c).2.toTower :=
    Φ.isClosedPointTower_internalBlowupTower F b s c
  have hsum_one : (∑ l : ZMod n, Pi.single (u l) (1 : ℤ)) = (fun _ : Φ.Ray ↦ (1 : ℤ)) := by
    ext ρ
    rw [Finset.sum_apply]
    simpa only [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using
      (Equiv.sum_comp u fun σ ↦ if ρ = σ then (1 : ℤ) else 0)
  have hD : (Φ.internalBlowupTower F b s c).2.toTower.picardHom
      (Fan.markedBoundaryMap F hΦ s (fun _ ↦ 1)) =
      Additive.ofMul (ofInternalBlowup F hΦ hc b u hu s c).boundaryLineBundleClass := by
    rw [← hsum_one, map_sum, map_sum,
      (ofInternalBlowup F hΦ hc b u hu s c).ofMul_boundaryLineBundleClass_eq_sum]
    exact Finset.sum_congr rfl fun l _ ↦
      picardHom_markedBoundaryMap_single_eq_ofInternalBlowup F hΦ hc b u hu s c l
  have hpair := (hU.picardMarkingIsometry F).map_app
    (Fan.markedBoundaryMap F hΦ s (fun _ ↦ 1))
    (Fan.markedBoundaryMap F hΦ s (Pi.single (u j) 1))
  rw [hU.picardMarkingIsometry_apply F, hU.picardMarkingIsometry_apply F,
    picardHom_markedBoundaryMap_single_eq_ofInternalBlowup F hΦ hc b u hu s c j, hD] at hpair
  have hdeg := Φ.markedBoundaryMap_single_pairing_markedBoundaryMap F hΦ hc b u s hu
    (fun _ ↦ 1) j
  have hval := (Chow.intersectionBilinForm_apply F
    (ofInternalBlowup F hΦ hc b u hu s c).surface _ _).symm.trans (hpair.trans hdeg)
  simp only [toMul_ofMul] at hval
  rw [Chow.classIntersectionNumber_comm, hval]
  ring

open Classical in
/-- **Characterization of nef square-zero internal blow-ups.** An ordered
internal blow-up of a complete regular toric surface is nef square-zero (`D` nef and `D² = 0`) if
and only if each ray `u j` receives exactly `D'_{u(j)}² + 2` blow-up centers. -/
theorem isNefSquareZero_ofInternalBlowup_iff (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ) :
    letI : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
      hΦ.smoothOfRelativeDimension_finiteFanScheme F b
    letI : Nonempty Φ.cones := hc.nonempty_cones
    letI : (Φ.finiteFanScheme F).IsProjectiveOver F :=
      Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b
    (ofInternalBlowup F hΦ hc b u hu s c).IsNefSquareZero ↔
      ∀ j : ZMod n, ((Finset.univ.filter fun t ↦ s t = u j).card : ℤ) =
        Φ.rayBoundarySelfIntersection F hΦ (u j) + 2 := by
  let : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
    hΦ.smoothOfRelativeDimension_finiteFanScheme F b
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b
  rw [(ofInternalBlowup F hΦ hc b u hu s c).isNefSquareZero_iff_forall_boundaryPrime_eq_zero]
  refine forall_congr' fun j ↦ ?_
  rw [classIntersectionNumber_ofInternalBlowup_boundary_boundaryPrime F hΦ hc b u hu s c j]
  omega

end AlgClosed

end QPainleve.CyclePair
