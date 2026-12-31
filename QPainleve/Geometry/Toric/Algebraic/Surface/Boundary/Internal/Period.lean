/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LogCalabiYau.Period.Anticanonical
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Internal.LogCalabiYau

import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.Period.Surjectivity
import QPainleve.LinearAlgebra.PerfectPairing.Neg
import TauCeti.LinearAlgebra.Matrix.Dual.Basic

/-!
# Period variation and surjectivity for internal blow-ups of toric surfaces

Connects the intrinsic anticanonical period `CyclePair.period` of `CyclePair.ofInternalBlowup`
to the toric ordered boundary period, yielding:

* **Variation of periods under center parameters** (`period_ofInternalBlowup_div`,
  `period_ofInternalBlowup_eq_iff`), matching Layer 7 (§7.4) of Tau Ceti's `LogCalabiYauPairs`
  roadmap;
* **Surjectivity of the period map** (`exists_ofInternalBlowup_period`), matching Layer 7 (§7.5)
  of Tau Ceti's `LogCalabiYauPairs` roadmap.

## Main declarations

* `QPainleve.CyclePair.period_ofInternalBlowup_div`: ratio of periods for two center parameter
  tuples `c, d : Fin r → Fˣ`.
* `QPainleve.CyclePair.period_ofInternalBlowup_eq_iff`: periods of `c` and `d` agree in toric
  coordinates iff `∏ j, c j ^ x j = ∏ j, d j ^ x j` for every charge relation `x`.
* `QPainleve.CyclePair.exists_ofInternalBlowup_period`: surjectivity of the period map onto
  `Hom(ker V, Fˣ)` over an algebraically closed field of characteristic `≠ 2`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Module Multiplicative QPainleve
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.BlowupTower TauCeti.Toric
open Scheme.IdealSheafData

namespace QPainleve.CyclePair

variable (F : Type) [Field F] [IsAlgClosed F] [NeZero (2 : F)] {N V : Type}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

private theorem period_ofInternalBlowup_eq_orderedBoundaryPeriod
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c : Fin r → Fˣ)
    (x : (ofInternalBlowup F hΦ hc b u hu s c).boundaryOrthogonal) :
    letI : Nonempty Φ.cones := hc.nonempty_cones
    letI : (Φ.finiteFanScheme F).IsProjectiveOver F :=
      Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b
    letI : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
      hΦ.smoothOfRelativeDimension_finiteFanScheme F b
    letI : IsProper (Φ.finiteFanSchemeToSpec F) := by
      rw [← Φ.finiteFanScheme_over F]
      infer_instance
    letI : PrestableFamily ((Φ.boundaryIdealSheaf F).subscheme ↘ Spec (.of F)) :=
      Φ.prestableFamily_boundary F hΦ hc (by simpa using Module.finrank_eq_card_basis b)
    letI : LinearMap.IsPerfPair (Chow.intersectionBilinForm F (Φ.finiteFanScheme F)) :=
      Chow.isPerfPair_intersectionBilinForm_of_isRationalOver F (Φ.finiteFanScheme F)
    letI : LinearMap.IsPerfPair
        ((Chow.intersectionBilinForm F (Φ.finiteFanScheme F)).prod
          (-(dotProductBilin ℤ ℤ : LinearMap.BilinForm ℤ (Fin r → ℤ)))) :=
      LinearMap.BilinForm.isPerfPair_prod_iff.mpr ⟨inferInstance, inferInstance⟩
    let B := Φ.nodalCycleNumberingOfCyclicRays F hΦ hc b u hu
    let T := toricPresentation_ofInternalBlowup F hΦ hc b u hu s c
    (ofInternalBlowup F hΦ hc b u hu s c).period (ofAdd x) =
      Fan.orderedBoundaryPeriod F hΦ b s B c
        (ofAdd (T.boundaryOrthogonalEquivChargeKernel x)) := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b
  let : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
    hΦ.smoothOfRelativeDimension_finiteFanScheme F b
  let : IsProper (Φ.finiteFanSchemeToSpec F) := by
    rw [← Φ.finiteFanScheme_over F]
    infer_instance
  let : PrestableFamily ((Φ.boundaryIdealSheaf F).subscheme ↘ Spec (.of F)) :=
    Φ.prestableFamily_boundary F hΦ hc (by simpa using Module.finrank_eq_card_basis b)
  let : LinearMap.IsPerfPair (Chow.intersectionBilinForm F (Φ.finiteFanScheme F)) :=
    Chow.isPerfPair_intersectionBilinForm_of_isRationalOver F (Φ.finiteFanScheme F)
  let : LinearMap.IsPerfPair
      ((Chow.intersectionBilinForm F (Φ.finiteFanScheme F)).prod
        (-(dotProductBilin ℤ ℤ : LinearMap.BilinForm ℤ (Fin r → ℤ)))) :=
    LinearMap.BilinForm.isPerfPair_prod_iff.mpr ⟨inferInstance, inferInstance⟩
  let B := Φ.nodalCycleNumberingOfCyclicRays F hΦ hc b u hu
  let P := ofInternalBlowup F hΦ hc b u hu s c
  let T := toricPresentation_ofInternalBlowup F hΦ hc b u hu s c
  let h := Fan.internalBlowupTower_eq_alongBoundary F b s c
  let a := T.iso.symm ≪≫ eqToIso (congrArg Sigma.fst h)
  have htr := Fan.transport_boundaryPresentation F h.symm T.iso.symm
    (by
      have hover := T.iso_over
      dsimp only [T, toricPresentation_ofInternalBlowup,
        SurfacePair.toricPresentation_ofInternalBlowup] at hover
      simpa only [Iso.symm_inv, Fan.finiteFanScheme_over] using hover)
    (by
      have hrad := congrArg Scheme.IdealSheafData.support T.iso_boundary
      dsimp only [T, toricPresentation_ofInternalBlowup,
        SurfacePair.toricPresentation_ofInternalBlowup] at hrad
      simpa only [Iso.symm_inv, ← Scheme.IdealSheafData.radical_comap_of_isOpenImmersion,
        Scheme.IdealSheafData.support_radical] using hrad)
  have he : a.inv ≫ T.tower.toBase ≫ (P.surface ↘ Spec (.of F)) =
      (alongBoundary (Φ.boundaryIdealSheaf F).subschemeι
        (fun j ↦ (s j).internalCenter F b (c j))).2.toTower.toBase ≫
        (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
    htr.1.trans (by rw [Fan.finiteFanScheme_over])
  have hD : ((P.boundaryIdeal.comap T.tower.toBase).comap a.inv).support =
      (alongBoundary (Φ.boundaryIdealSheaf F).subschemeι
        (fun j ↦ (s j).internalCenter F b (c j))).2.boundaryι.ker.support :=
    htr.2
  let : LinearMap.IsPerfPair (Chow.intersectionBilinForm F P.surface) :=
    P.isPerfPair_intersectionBilinForm
  let g := Fan.toricBoundaryToBase F (fun j ↦ (s j).internalCenter F b (c j)) a hD
  let : g.IsOver (Spec (.of F)) := Fan.isOver_toricBoundaryToBase F _ a he hD
  have hsub : g.IsOrientedCycleSubdivision B P.cycle := by
    let eB := boundaryIso_ofInternalBlowup F hΦ hc b u hu s c
    have hg_eq : g = eB.hom := by
      apply (cancel_mono P.boundaryι).mp
      rw [Fan.toricBoundaryToBase_comp_subschemeι, boundaryIso_ofInternalBlowup_hom_comp]
      have hcomp : ∀ (V₁ V₂ : Σ Z, WithBoundary (Φ.boundaryIdealSheaf F).subschemeι r Z)
          (hV : V₁ = V₂),
          V₂.2.boundaryι ≫ (eqToIso (congrArg Sigma.fst hV)).inv = V₁.2.boundaryι := by
        rintro V₁ _ rfl
        simp
      change _ ≫ ((Iso.refl _).symm ≪≫ eqToIso (congrArg Sigma.fst h)).inv ≫
          BlowupTower.nil.toBase = _
      rw [Iso.refl_symm, Iso.refl_trans, BlowupTower.toBase_nil, Category.comp_id]
      exact hcomp (Φ.internalBlowupTower F b s c) _ h
    rw [hg_eq]
    refine eB.isOrientedCycleSubdivision_of_cycleOrientationSign_eq_one B P.cycle ?_
    rw [boundaryCycleAction_boundaryIso_ofInternalBlowup, map_one]
  have hper := Fan.markedBoundaryPeriod_eq_orderedBoundaryPeriod F hΦ b s B T.isNodal a he hD
    P.isEffectiveCartier_boundaryIdeal P.genus_blowupComponent_eq_zero P.cycle hsub
  have hval := DFunLike.congr_fun hper (ofAdd (T.boundaryOrthogonalEquivChargeKernel x))
  rw [Fan.markedBoundaryPeriod_apply] at hval
  have hlhs : (Fan.markedBoundaryChargeEquiv F hΦ b s T.isNodal a he hD).symm
      (T.boundaryOrthogonalEquivChargeKernel x) = x := by
    rw [T.boundaryOrthogonalEquivChargeKernel_eq he hD, LinearEquiv.symm_apply_apply]
  rw [hlhs] at hval
  change P.period (ofAdd x) = _
  rw [P.period_def,
    P.isEffectiveCartier_boundaryIdeal.anticanonicalBoundaryPeriod_eq_boundaryPeriod
      P.cycle P.anticanonical P.genus_blowupComponent_eq_zero]
  exact hval

/-- **Variation of the period map on `CyclePair`s.** Changing the internal blow-up center
parameters from `d` to `c` rescales the anticanonical period of `CyclePair.ofInternalBlowup` (in
toric coordinates) at a charge relation `x` by `∏ j, (d j / c j) ^ x j`. -/
theorem period_ofInternalBlowup_div (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c d : Fin r → Fˣ)
    (x : LinearMap.ker (Fintype.linearCombination ℤ (Fan.Ray.primitiveGenerator ∘ s))) :
    let Pc := ofInternalBlowup F hΦ hc b u hu s c
    let Pd := ofInternalBlowup F hΦ hc b u hu s d
    let Tc := toricPresentation_ofInternalBlowup F hΦ hc b u hu s c
    let Td := toricPresentation_ofInternalBlowup F hΦ hc b u hu s d
    Pc.period (ofAdd (Tc.boundaryOrthogonalEquivRelation.symm x)) /
      Pd.period (ofAdd (Td.boundaryOrthogonalEquivRelation.symm x)) =
      ∏ j, (d j / c j) ^ (x : Fin r → ℤ) j := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b
  let : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
    hΦ.smoothOfRelativeDimension_finiteFanScheme F b
  let : IsProper (Φ.finiteFanSchemeToSpec F) := by
    rw [← Φ.finiteFanScheme_over F]
    infer_instance
  let : PrestableFamily ((Φ.boundaryIdealSheaf F).subscheme ↘ Spec (.of F)) :=
    Φ.prestableFamily_boundary F hΦ hc (by simpa using Module.finrank_eq_card_basis b)
  let : LinearMap.IsPerfPair (Chow.intersectionBilinForm F (Φ.finiteFanScheme F)) :=
    Chow.isPerfPair_intersectionBilinForm_of_isRationalOver F (Φ.finiteFanScheme F)
  let : LinearMap.IsPerfPair
      ((Chow.intersectionBilinForm F (Φ.finiteFanScheme F)).prod
        (-(dotProductBilin ℤ ℤ : LinearMap.BilinForm ℤ (Fin r → ℤ)))) :=
    LinearMap.BilinForm.isPerfPair_prod_iff.mpr ⟨inferInstance, inferInstance⟩
  let B := Φ.nodalCycleNumberingOfCyclicRays F hΦ hc b u hu
  have hcomp : ∀ j,
      (Φ.boundaryIdealSheaf F).subscheme.dualGraphVertexEquiv Empty.elim (B.vertex j) =
        Φ.boundaryNormalizationComponentEquiv F (u j) := fun j ↦ by
    simpa only [← Scheme.NodalCycleNumbering.component_apply] using
      Φ.component_nodalCycleNumberingOfCyclicRays F hΦ hc b u hu j
  have hdet : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 :=
    fun j ↦ (hu j).1
  have hnodes : ∀ j, ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ ∧
      (Φ.boundaryIdealSheaf F).subschemeι
        ((Φ.boundaryIdealSheaf F).subscheme.dualGraphEdgeEquiv Empty.elim (B.edge j)).val =
        (Φ.distinguishedSection (R := F) σ) (IsLocalRing.closedPoint F) :=
    Φ.node_nodalCycleNumberingOfCyclicRays F hΦ hc b u hu
  dsimp only
  rw [period_ofInternalBlowup_eq_orderedBoundaryPeriod F hΦ hc b u hu s c,
    period_ofInternalBlowup_eq_orderedBoundaryPeriod F hΦ hc b u hu s d]
  have hkey (e : Fin r → Fˣ) :
      let T := toricPresentation_ofInternalBlowup F hΦ hc b u hu s e
      T.boundaryOrthogonalEquivChargeKernel (T.boundaryOrthogonalEquivRelation.symm x) =
        (Fan.rayChargeKernelEquiv s).symm x := by
    let T := toricPresentation_ofInternalBlowup F hΦ hc b u hu s e
    apply (Fan.rayChargeKernelEquiv s).injective
    rw [← T.boundaryOrthogonalEquivRelation_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [hkey c, hkey d]
  simpa only [Fan.rayChargeKernelEquiv_symm_apply] using
    Fan.orderedBoundaryPeriod_div F hΦ b s B u hcomp hdet hnodes c d
      ((Fan.rayChargeKernelEquiv s).symm x)

/-- Two internal blow-up parameter tuples `c, d : Fin r → Fˣ` produce the same anticanonical
period character (in toric coordinates) if and only if `∏ j, c j ^ x j = ∏ j, d j ^ x j` for
every charge relation `x ∈ ker (Fintype.linearCombination ℤ (Ray.primitiveGenerator ∘ s))`. -/
theorem period_ofInternalBlowup_eq_iff (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray) (c d : Fin r → Fˣ) :
    let Pc := ofInternalBlowup F hΦ hc b u hu s c
    let Pd := ofInternalBlowup F hΦ hc b u hu s d
    let Tc := toricPresentation_ofInternalBlowup F hΦ hc b u hu s c
    let Td := toricPresentation_ofInternalBlowup F hΦ hc b u hu s d
    (∀ x : LinearMap.ker (Fintype.linearCombination ℤ (Fan.Ray.primitiveGenerator ∘ s)),
      Pc.period (ofAdd (Tc.boundaryOrthogonalEquivRelation.symm x)) =
        Pd.period (ofAdd (Td.boundaryOrthogonalEquivRelation.symm x))) ↔
      ∀ x ∈ LinearMap.ker (Fintype.linearCombination ℤ (Fan.Ray.primitiveGenerator ∘ s)),
        (∏ j, c j ^ x j) = ∏ j, d j ^ x j := by
  constructor
  · intro h x hx
    have hdiv := period_ofInternalBlowup_div F hΦ hc b u hu s c d ⟨x, hx⟩
    dsimp only at hdiv
    rw [h ⟨x, hx⟩, div_self'] at hdiv
    simp only [div_zpow, Finset.prod_div_distrib] at hdiv
    exact (div_eq_one.mp hdiv.symm).symm
  · intro h x
    have hdiv := period_ofInternalBlowup_div F hΦ hc b u hu s c d x
    dsimp only at hdiv
    simp only [div_zpow, Finset.prod_div_distrib, h x.val x.property, div_self'] at hdiv
    exact div_eq_one.mp hdiv

/-- **Surjectivity of the period map on `CyclePair`s.** For any complete regular toric surface
`X_Φ` and any ordered tuple of boundary rays `s : Fin r → Φ.Ray`, every character
`φ : ker (Fintype.linearCombination ℤ (Ray.primitiveGenerator ∘ s)) →* Fˣ` is realized as the
period character of `CyclePair.ofInternalBlowup F hΦ hc b u hu s c` (in toric coordinates) for
some choice of internal center parameters `c : Fin r → Fˣ`. -/
theorem exists_ofInternalBlowup_period (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    {r : ℕ} (s : Fin r → Φ.Ray)
    (φ : Multiplicative
      (LinearMap.ker (Fintype.linearCombination ℤ (Fan.Ray.primitiveGenerator ∘ s))) →* Fˣ) :
    ∃ c : Fin r → Fˣ,
      let P := ofInternalBlowup F hΦ hc b u hu s c
      let T := toricPresentation_ofInternalBlowup F hΦ hc b u hu s c
      ∀ x : P.boundaryOrthogonal,
        P.period (ofAdd x) = φ (ofAdd (T.boundaryOrthogonalEquivRelation x)) := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b
  let : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
    hΦ.smoothOfRelativeDimension_finiteFanScheme F b
  let : IsProper (Φ.finiteFanSchemeToSpec F) := by
    rw [← Φ.finiteFanScheme_over F]
    infer_instance
  let : PrestableFamily ((Φ.boundaryIdealSheaf F).subscheme ↘ Spec (.of F)) :=
    Φ.prestableFamily_boundary F hΦ hc (by simpa using Module.finrank_eq_card_basis b)
  let : LinearMap.IsPerfPair (Chow.intersectionBilinForm F (Φ.finiteFanScheme F)) :=
    Chow.isPerfPair_intersectionBilinForm_of_isRationalOver F (Φ.finiteFanScheme F)
  let : LinearMap.IsPerfPair
      ((Chow.intersectionBilinForm F (Φ.finiteFanScheme F)).prod
        (-(dotProductBilin ℤ ℤ : LinearMap.BilinForm ℤ (Fin r → ℤ)))) :=
    LinearMap.BilinForm.isPerfPair_prod_iff.mpr ⟨inferInstance, inferInstance⟩
  let B := Φ.nodalCycleNumberingOfCyclicRays F hΦ hc b u hu
  have hcomp : ∀ j,
      (Φ.boundaryIdealSheaf F).subscheme.dualGraphVertexEquiv Empty.elim (B.vertex j) =
        Φ.boundaryNormalizationComponentEquiv F (u j) := fun j ↦ by
    simpa only [← Scheme.NodalCycleNumbering.component_apply] using
      Φ.component_nodalCycleNumberingOfCyclicRays F hΦ hc b u hu j
  have hdet : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 :=
    fun j ↦ (hu j).1
  have hnodes : ∀ j, ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ ∧
      (Φ.boundaryIdealSheaf F).subschemeι
        ((Φ.boundaryIdealSheaf F).subscheme.dualGraphEdgeEquiv Empty.elim (B.edge j)).val =
        (Φ.distinguishedSection (R := F) σ) (IsLocalRing.closedPoint F) :=
    Φ.node_nodalCycleNumberingOfCyclicRays F hΦ hc b u hu
  let ψ : Multiplicative (Fan.rayChargeMap s).ker →* Fˣ :=
    φ.comp (Fan.rayChargeKernelEquiv s).toAddEquiv.toMultiplicative.toMonoidHom
  obtain ⟨c, hcper⟩ :=
    Fan.orderedBoundaryPeriod_surjective F hΦ b s B u hcomp hdet hnodes ψ
  refine ⟨c, fun x ↦ ?_⟩
  rw [period_ofInternalBlowup_eq_orderedBoundaryPeriod F hΦ hc b u hu s c x, hcper]
  exact congrArg φ (congrArg ofAdd
    ((toricPresentation_ofInternalBlowup F hΦ hc b u hu s c).boundaryOrthogonalEquivRelation_apply
      x).symm)

end QPainleve.CyclePair
