/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.Boundary.Complexity
public import QPainleve.AlgebraicGeometry.LogCalabiYau.Numerics
public import QPainleve.AlgebraicGeometry.LogCalabiYau.ToricModel.Basic
public import QPainleve.AlgebraicGeometry.LogCalabiYau.ToricModel.Rationality
public import QPainleve.Geometry.Toric.Algebraic.Surface.CyclicOrder.BoundaryOrthogonal
public import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.Orthogonal

import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Basic
import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.Complexity
import QPainleve.Geometry.Toric.Algebraic.Surface.Subdivision.Projective

/-!
# Toric coordinates on the boundary orthogonal complement of a toric presentation

Given a toric presentation `P : D.ToricPresentation (X ↘ Spec k) b i r` of a surface pair over an
algebraically closed field `k`, this file identifies the geometric boundary orthogonal complement
`D^⊥ ⊆ Pic(X)` directly with:

1. the ray-charge relation kernel `ker (Fintype.linearCombination ℤ (u ∘ j))` (and
   `(rayChargeMap P.rays).ker`), and
2. Tau Ceti's combinatorial `RayCycle.boundaryOrthogonal` via an isometry of bilinear forms.

From these bridges we immediately deduce the rank formula `rank D^⊥ = r - 2` (when the center rays
span `ℚ ⊗[ℤ] N`), triviality for `r ≤ 1`, and the clockwise ordered-form identity
`b(Φ κ, Φ λ) = -(κ · λ)` directly on `X`, matching Layer 7 (§7.2) of Tau Ceti's
`LogCalabiYauPairs` roadmap.

## Main declarations

* `ToricPresentation.boundaryOrthogonalEquivChargeKernel`:
  linear equivalence `D.boundaryOrthogonal k ≃ₗ[ℤ] (Fan.rayChargeMap P.rays).ker`.
* `ToricPresentation.boundaryOrthogonalEquivRelation`:
  linear equivalence `D.boundaryOrthogonal k ≃ₗ[ℤ] ker (Fintype.linearCombination ℤ ...)`.
* `ToricPresentation.boundaryOrthogonalIsometry_rayCycle`:
  isometry between Tau Ceti's `RayCycle.boundaryOrthogonal` and `D.boundaryOrthogonal k`.
* `ToricPresentation.finrank_boundaryOrthogonal_of_span_baseChange`:
  `finrank ℤ (D.boundaryOrthogonal k) = r - 2` when the center rays span `ℚ ⊗[ℤ] N`.
* `ToricPresentation.boundaryOrthogonal_eq_bot_of_card_le_one`:
  `D.boundaryOrthogonal k = ⊥` when `r ≤ 1`.
* `ToricPresentation.orderedForm_boundaryOrthogonalEquivRelation`:
  clockwise ordered-form identity `orderedForm (Φ κ) (Φ λ) = -(κ · λ)` on `D^⊥`.
* `ToricPresentation.negBoundaryOrthogonalIsometry_orderedForm`:
  isometry between `-D^⊥` and the restricted clockwise ordered form on `ker V`.
* `QPainleve.CyclePair.boundaryOrthogonalLattice`,
  `QPainleve.CyclePair.isEven_boundaryOrthogonalLattice`, and
  `QPainleve.CyclePair.negBoundaryOrthogonalLatticeIsometry_orderedForm`:
  Tau Ceti `IntegralLattice` model of `D^⊥`, evenness, and lattice isometry
  `-D^⊥ ≅ orderedFormLattice`.
* `QPainleve.CyclePair.finrank_boundaryOrthogonal_of_isNefSquareZero`:
  rank formula `rank D^⊥ = 10 - n` for nef square-zero cycle pairs with spanning centers.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.Toric TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.IdealSheafData.ToricPresentation

variable {k : Type} [Field k] [IsAlgClosed k]
  {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {b : Module.Basis (Fin 2) ℤ N}
  {X : Scheme} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
  {D : X.IdealSheafData} {r : ℕ}
  (P : D.ToricPresentation (X ↘ Spec (.of k)) b i r)

local notation "S" => Spec (CommRingCat.of k)

omit [IsAlgClosed k] [X.IsProjectiveOver k] [SmoothOfRelativeDimension 2 (X ↘ S)] in
private theorem alongBoundary_data :
    let h := Fan.internalBlowupTower_eq_alongBoundary k b P.rays P.parameters
    let a := P.iso.symm ≪≫ eqToIso (congrArg Sigma.fst h)
    a.inv ≫ P.tower.toBase ≫ (X ↘ S) =
      (TauCeti.AlgebraicGeometry.BlowupTower.alongBoundary
        (P.fan.boundaryIdealSheaf k).subschemeι
        (fun j ↦ (P.rays j).internalCenter k b (P.parameters j))).2.toTower.toBase ≫
        ((P.fan.finiteFanScheme k) ↘ S) ∧
    ((D.comap P.tower.toBase).comap a.inv).support =
      (TauCeti.AlgebraicGeometry.BlowupTower.alongBoundary
        (P.fan.boundaryIdealSheaf k).subschemeι
        (fun j ↦ (P.rays j).internalCenter k b (P.parameters j))).2.boundaryι.ker.support := by
  have he : P.iso.symm.inv ≫ P.tower.toBase ≫ (X ↘ S) =
      (Fan.internalBlowupTower k b P.rays P.parameters).2.toTower.toBase ≫
        ((P.fan.finiteFanScheme k) ↘ S) := by
    simpa only [Iso.symm_inv, Fan.finiteFanScheme_over] using P.iso_over
  have hD : ((D.comap P.tower.toBase).comap P.iso.symm.inv).support =
      (Fan.internalBlowupTower k b P.rays P.parameters).2.boundaryι.ker.support := by
    have hrad := congrArg Scheme.IdealSheafData.support P.iso_boundary
    simpa only [Iso.symm_inv, ← Scheme.IdealSheafData.radical_comap_of_isOpenImmersion,
      Scheme.IdealSheafData.support_radical] using hrad
  have htr := Fan.transport_boundaryPresentation k
    (Fan.internalBlowupTower_eq_alongBoundary k b P.rays P.parameters).symm P.iso.symm he hD
  exact ⟨htr.1.trans (by rw [Fan.finiteFanScheme_over]), htr.2⟩

/-- The toric-coordinates equivalence identifying `D^⊥ ⊆ Pic(X)` with the charge kernel
`(Fan.rayChargeMap P.rays).ker`. -/
def boundaryOrthogonalEquivChargeKernel :
    letI : IsIntegral X := P.isIntegral
    D.boundaryOrthogonal k ≃ₗ[ℤ] (Fan.rayChargeMap P.rays).ker :=
  letI : IsIntegral X := P.isIntegral
  letI : Scheme.IsRationalOver (X ↘ S) := P.isRationalOver
  letI : LinearMap.IsPerfPair (Chow.intersectionBilinForm k X) :=
    Chow.isPerfPair_intersectionBilinForm_of_isRationalOver k X
  letI : Nonempty P.fan.cones := P.complete.nonempty_cones
  letI : (P.fan.finiteFanScheme k).IsProjectiveOver k :=
    P.fan.isProjectiveOver_finiteFanScheme_of_isComplete k P.regular P.complete b
  let h := Fan.internalBlowupTower_eq_alongBoundary k b P.rays P.parameters
  let a := P.iso.symm ≪≫ eqToIso (congrArg Sigma.fst h)
  Fan.markedBoundaryChargeEquiv k P.regular b P.rays P.isNodal a
    P.alongBoundary_data.1 P.alongBoundary_data.2

/-- Characteristic identification of `boundaryOrthogonalEquivChargeKernel` with
`Fan.markedBoundaryChargeEquiv`. -/
theorem boundaryOrthogonalEquivChargeKernel_eq
    (he :
      (P.iso.symm ≪≫ eqToIso
          (congrArg Sigma.fst
            (Fan.internalBlowupTower_eq_alongBoundary k b P.rays P.parameters))).inv ≫
        P.tower.toBase ≫ (X ↘ S) =
      (TauCeti.AlgebraicGeometry.BlowupTower.alongBoundary
        (P.fan.boundaryIdealSheaf k).subschemeι
        (fun j ↦ (P.rays j).internalCenter k b (P.parameters j))).2.toTower.toBase ≫
        ((P.fan.finiteFanScheme k) ↘ S))
    (hD :
      ((D.comap P.tower.toBase).comap
        (P.iso.symm ≪≫ eqToIso
          (congrArg Sigma.fst
            (Fan.internalBlowupTower_eq_alongBoundary k b P.rays P.parameters))).inv).support =
      (TauCeti.AlgebraicGeometry.BlowupTower.alongBoundary
        (P.fan.boundaryIdealSheaf k).subschemeι
        (fun j ↦ (P.rays j).internalCenter k b (P.parameters j))).2.boundaryι.ker.support) :
    letI : IsIntegral X := P.isIntegral
    letI : Scheme.IsRationalOver (X ↘ S) := P.isRationalOver
    letI : LinearMap.IsPerfPair (Chow.intersectionBilinForm k X) :=
      Chow.isPerfPair_intersectionBilinForm_of_isRationalOver k X
    letI : Nonempty P.fan.cones := P.complete.nonempty_cones
    letI : (P.fan.finiteFanScheme k).IsProjectiveOver k :=
      P.fan.isProjectiveOver_finiteFanScheme_of_isComplete k P.regular P.complete b
    P.boundaryOrthogonalEquivChargeKernel =
      Fan.markedBoundaryChargeEquiv k P.regular b P.rays P.isNodal
        (P.iso.symm ≪≫ eqToIso
          (congrArg Sigma.fst (Fan.internalBlowupTower_eq_alongBoundary k b P.rays P.parameters)))
        he hD :=
  (rfl)

/-- The toric-coordinates equivalence identifying `D^⊥ ⊆ Pic(X)` with the relation kernel
`ker (Fintype.linearCombination ℤ (Ray.primitiveGenerator ∘ P.rays))`. -/
def boundaryOrthogonalEquivRelation :
    letI : IsIntegral X := P.isIntegral
    D.boundaryOrthogonal k ≃ₗ[ℤ]
      LinearMap.ker (Fintype.linearCombination ℤ (Fan.Ray.primitiveGenerator ∘ P.rays)) :=
  P.boundaryOrthogonalEquivChargeKernel.trans (Fan.rayChargeKernelEquiv P.rays)

/-- Evaluation of `boundaryOrthogonalEquivRelation` through `boundaryOrthogonalEquivChargeKernel`.
-/
theorem boundaryOrthogonalEquivRelation_apply
    (x : letI : IsIntegral X := P.isIntegral; D.boundaryOrthogonal k) :
    P.boundaryOrthogonalEquivRelation x =
      Fan.rayChargeKernelEquiv P.rays (P.boundaryOrthogonalEquivChargeKernel x) :=
  (rfl)

/-- **Geometric–combinatorial boundary-orthogonal isometry.** For any positively oriented cyclic
ray numbering `u` of `P.fan`, Tau Ceti's combinatorial `RayCycle.boundaryOrthogonal` is isometric
to the geometric boundary orthogonal complement `D^⊥ ⊆ Pic(X)` with the restricted intersection
pairing. -/
def boundaryOrthogonalIsometry_rayCycle {n : ℕ} [NeZero n] (u : ZMod n ≃ P.fan.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : P.fan.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    letI : IsIntegral X := P.isIntegral
    letI : Module.Free ℤ N := Module.Free.of_basis b
    let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
    let c := P.fan.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
    ((c.blowupIntersectionForm hN (Fin r)).restrict
        (c.boundaryOrthogonal hN (u.symm ∘ P.rays))).IsometryEquiv
      ((Chow.intersectionBilinForm k X).restrict (D.boundaryOrthogonal k)) :=
  letI : IsIntegral X := P.isIntegral
  letI : Nonempty P.fan.cones := P.complete.nonempty_cones
  letI : (P.fan.finiteFanScheme k).IsProjectiveOver k :=
    P.fan.isProjectiveOver_finiteFanScheme_of_isComplete k P.regular P.complete b
  have hdim : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  letI : SmoothOfRelativeDimension 2 (P.fan.finiteFanScheme k ↘ S) :=
    P.regular.smoothOfRelativeDimension_finiteFanScheme k b
  let h := Fan.internalBlowupTower_eq_alongBoundary k b P.rays P.parameters
  let a := P.iso.symm ≪≫ eqToIso (congrArg Sigma.fst h)
  let e₁ := P.fan.rayCycleBoundaryOrthogonalIsometry k P.regular P.complete b u hu P.rays
  let e₂ := Fan.orthogonalMarkingIsometry k P.regular hdim P.rays
    (fun j ↦ (b.detDualEquiv (P.rays j).primitiveGenerator).toAddMonoidHom)
    (fun j ↦ b.detDualEquiv_self _) (fun j ↦ (P.rays j).surjective_detCharacter b)
    P.parameters (fun j ↦ (P.rays j).internalCenter k b (P.parameters j))
    (fun j ↦ (P.rays j).internalCenter_val k b (P.parameters j))
    P.isNodal a P.alongBoundary_data.1 P.alongBoundary_data.2
  let e₃ : ((Chow.intersectionBilinForm k X).restrict
        ((Chow.intersectionBilinForm k X).orthogonal _)).IsometryEquiv
      ((Chow.intersectionBilinForm k X).restrict (D.boundaryOrthogonal k)) :=
    { toLinearEquiv := LinearEquiv.ofEq _ _ (D.boundaryOrthogonal_def k).symm
      map_app' _ _ := rfl }
  (e₁.trans e₂.symm).trans e₃

/-- **Rank formula for `D^⊥`.** If the primitive generators of the center rays of a toric
presentation span `ℚ ⊗[ℤ] N`, then `D^⊥ ⊆ Pic(X)` has rank `r - 2`. -/
theorem finrank_boundaryOrthogonal_of_span_baseChange
    (hspan : Submodule.span ℚ
      (Set.range fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] (P.rays j).primitiveGenerator) = ⊤) :
    letI : IsIntegral X := P.isIntegral
    Module.finrank ℤ (D.boundaryOrthogonal k) = r - 2 := by
  let : IsIntegral X := P.isIntegral
  obtain ⟨n, hn, u, hu⟩ := Fan.exists_cyclicRayNumbering b P.regular P.complete
  let : Module.Free ℤ N := Module.Free.of_basis b
  let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  let c := P.fan.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
  have hcspan : Submodule.span ℚ
      (Set.range fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] c ((u.symm ∘ P.rays) j)) = ⊤ := by
    simpa [c, Function.comp_apply, Equiv.apply_symm_apply] using hspan
  rw [← (P.boundaryOrthogonalIsometry_rayCycle u hu).toLinearEquiv.finrank_eq]
  simpa using c.finrank_boundaryOrthogonal_of_span_baseChange hN (u.symm ∘ P.rays) hcspan

/-- With at most one internal blow-up center (`r ≤ 1`), the boundary orthogonal complement
`D^⊥ ⊆ Pic(X)` is trivial. -/
theorem boundaryOrthogonal_eq_bot_of_card_le_one (hr : r ≤ 1) :
    letI : IsIntegral X := P.isIntegral
    D.boundaryOrthogonal k = ⊥ := by
  let : IsIntegral X := P.isIntegral
  obtain ⟨n, hn, u, hu⟩ := Fan.exists_cyclicRayNumbering b P.regular P.complete
  let : Module.Free ℤ N := Module.Free.of_basis b
  let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  let c := P.fan.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨p, hp⟩ := (P.boundaryOrthogonalIsometry_rayCycle u hu).toLinearEquiv.surjective ⟨y, hy⟩
  have hp0 : p = 0 := Subtype.ext ((Submodule.mem_bot ℤ).mp
    (c.boundaryOrthogonal_eq_bot_of_card_le_one hN (u.symm ∘ P.rays) (by simpa using hr) ▸
      p.property))
  have hy0 : (⟨y, hy⟩ : D.boundaryOrthogonal k) = 0 := by
    rw [← hp, hp0, map_zero]
  exact (Submodule.mem_bot ℤ).mpr (congrArg Subtype.val hy0)

/-- **Clockwise ordered-form identity on `D^⊥`.** When the internal centers `P.rays : Fin r →
P.fan.Ray` appear in clockwise order along the cyclic ray numbering `u` starting at `i₀`, Tau
Ceti's ordered form on `ker V` evaluated on `boundaryOrthogonalEquivRelation` is the negative of
the surface intersection pairing on `D^⊥ ⊆ Pic(X)`. -/
theorem orderedForm_boundaryOrthogonalEquivRelation {n : ℕ} [NeZero n] (u : ZMod n ≃ P.fan.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : P.fan.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    (i₀ : ZMod n)
    (hs : Monotone ((TauCeti.zmodTorsorClockwiseEquiv i₀).symm ∘ u.symm ∘ P.rays))
    (x y : letI : IsIntegral X := P.isIntegral; D.boundaryOrthogonal k) :
    letI : IsIntegral X := P.isIntegral
    LinearMap.BilinForm.orderedForm b.det.toMultilinearMap.toBilinMap
        (Fan.Ray.primitiveGenerator (Phi := P.fan) ∘ P.rays)
        (P.boundaryOrthogonalEquivRelation x).val
        (P.boundaryOrthogonalEquivRelation y).val =
      -Chow.intersectionBilinForm k X x.val y.val := by
  let : IsIntegral X := P.isIntegral
  let : Scheme.IsRationalOver (X ↘ S) := P.isRationalOver
  let : LinearMap.IsPerfPair (Chow.intersectionBilinForm k X) :=
    Chow.isPerfPair_intersectionBilinForm_of_isRationalOver k X
  let : Nonempty P.fan.cones := P.complete.nonempty_cones
  let : (P.fan.finiteFanScheme k).IsProjectiveOver k :=
    P.fan.isProjectiveOver_finiteFanScheme_of_isComplete k P.regular P.complete b
  have hdim : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  let : SmoothOfRelativeDimension 2 (P.fan.finiteFanScheme k ↘ S) :=
    P.regular.smoothOfRelativeDimension_finiteFanScheme k b
  let h := Fan.internalBlowupTower_eq_alongBoundary k b P.rays P.parameters
  let a := P.iso.symm ≪≫ eqToIso (congrArg Sigma.fst h)
  let e₂ := Fan.orthogonalMarkingIsometry k P.regular hdim P.rays
    (fun j ↦ (b.detDualEquiv (P.rays j).primitiveGenerator).toAddMonoidHom)
    (fun j ↦ b.detDualEquiv_self _) (fun j ↦ (P.rays j).surjective_detCharacter b)
    P.parameters (fun j ↦ (P.rays j).internalCenter k b (P.parameters j))
    (fun j ↦ (P.rays j).internalCenter_val k b (P.parameters j))
    P.isNodal a P.alongBoundary_data.1 P.alongBoundary_data.2
  let x' : (Chow.intersectionBilinForm k X).orthogonal _ :=
    (LinearEquiv.ofEq _ _ (D.boundaryOrthogonal_def k)) x
  let y' : (Chow.intersectionBilinForm k X).orthogonal _ :=
    (LinearEquiv.ofEq _ _ (D.boundaryOrthogonal_def k)) y
  have hval (z : D.boundaryOrthogonal k) :
      (P.boundaryOrthogonalEquivRelation z).val =
        (Fan.boundaryOrthogonalToRelation k P.regular P.rays
          (Chow.intersectionBilinForm k (P.fan.finiteFanScheme k))
          (e₂ ((LinearEquiv.ofEq _ _ (D.boundaryOrthogonal_def k)) z))).val := by
    rw [boundaryOrthogonalEquivRelation, LinearEquiv.trans_apply, Fan.rayChargeKernelEquiv_apply,
      boundaryOrthogonalEquivChargeKernel, Fan.markedBoundaryChargeEquiv_apply]
    exact (Fan.val_boundaryOrthogonalToRelation_orthogonalMarkingIsometry k P.regular hdim P.rays
      (fun j ↦ (b.detDualEquiv (P.rays j).primitiveGenerator).toAddMonoidHom)
      (fun j ↦ b.detDualEquiv_self _) (fun j ↦ (P.rays j).surjective_detCharacter b)
      P.parameters (fun j ↦ (P.rays j).internalCenter k b (P.parameters j))
      (fun j ↦ (P.rays j).internalCenter_val k b (P.parameters j))
      P.isNodal a P.alongBoundary_data.1 P.alongBoundary_data.2
      ((LinearEquiv.ofEq _ _ (D.boundaryOrthogonal_def k)) z)).symm
  rw [hval x, hval y, P.fan.orderedForm_boundaryOrthogonalToRelation k P.regular P.complete b u hu
    P.rays i₀ hs (e₂ x') (e₂ y')]
  exact congrArg Neg.neg (e₂.map_app y' x')

/-- **Clockwise ordered-form isometry on `-D^⊥`.** Packages
`orderedForm_boundaryOrthogonalEquivRelation` as a `BilinForm.IsometryEquiv` identifying the
negated intersection pairing on `D^⊥` with Tau Ceti's clockwise ordered form on `ker V`. -/
def negBoundaryOrthogonalIsometry_orderedForm {n : ℕ} [NeZero n] (u : ZMod n ≃ P.fan.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : P.fan.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    (i₀ : ZMod n)
    (hs : Monotone ((TauCeti.zmodTorsorClockwiseEquiv i₀).symm ∘ u.symm ∘ P.rays)) :
    letI : IsIntegral X := P.isIntegral
    (-((Chow.intersectionBilinForm k X).restrict (D.boundaryOrthogonal k))).IsometryEquiv
      ((LinearMap.BilinForm.orderedForm b.det.toMultilinearMap.toBilinMap
          (Fan.Ray.primitiveGenerator (Phi := P.fan) ∘ P.rays)).restrict
        (LinearMap.ker (Fintype.linearCombination ℤ
          (Fan.Ray.primitiveGenerator (Phi := P.fan) ∘ P.rays)))) where
  toLinearEquiv := P.boundaryOrthogonalEquivRelation
  map_app' x y := P.orderedForm_boundaryOrthogonalEquivRelation u hu i₀ hs x y

@[simp]
theorem negBoundaryOrthogonalIsometry_orderedForm_apply {n : ℕ} [NeZero n] (u : ZMod n ≃ P.fan.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : P.fan.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    (i₀ : ZMod n)
    (hs : Monotone ((TauCeti.zmodTorsorClockwiseEquiv i₀).symm ∘ u.symm ∘ P.rays))
    (x : letI : IsIntegral X := P.isIntegral; D.boundaryOrthogonal k) :
    P.negBoundaryOrthogonalIsometry_orderedForm u hu i₀ hs x =
      P.boundaryOrthogonalEquivRelation x :=
  (rfl)

include P in
/-- The boundary complexity of a torically presented pair equals its number of internal blow-up
centers `r`. -/
theorem hasBoundaryComplexity :
    letI : IsIntegral X := P.isIntegral
    D.HasBoundaryComplexity r := by
  let : IsIntegral X := P.isIntegral
  let : IsNoetherian X := isNoetherian_of_finiteType (X ↘ S)
  exact Fan.hasBoundaryComplexity_length_of_toricPresentation k P.regular b P.rays P.parameters
    P.complete P.isNodal P.iso.symm (by
      simpa only [Iso.symm_inv, Scheme.IdealSheafData.support_comap,
        Scheme.IdealSheafData.support_radical] using
        congrArg Scheme.IdealSheafData.support P.iso_boundary)

end AlgebraicGeometry.Scheme.IdealSheafData.ToricPresentation

namespace QPainleve.CyclePair

open AlgebraicGeometry TauCeti.Toric
open scoped TensorProduct

variable {k : Type} [Field k] [IsAlgClosed k]
  {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {b : Module.Basis (Fin 2) ℤ N}
  {n : ℕ} [NeZero n] (P : CyclePair k n) {r : ℕ}

/-- Every toric presentation of a nef square-zero `CyclePair` has `12 - n` internal centers,
where `n` is the number of boundary components. -/
theorem toricPresentation_length_eq_twelve_sub
    (T : P.boundaryIdeal.ToricPresentation (P.surface ↘ Spec (.of k)) b i r)
    (h : P.IsNefSquareZero) : r = 12 - n :=
  Fan.centerCount_eq_of_square_zero k T.regular T.complete T.rays T.parameters T.isNodal T.iso
    T.iso_boundary P.cycle P.isEffectiveCartier_boundaryIdeal P.anticanonical
    h.self_intersection_eq_zero

/-- The boundary complexity of a `CyclePair` admitting a toric presentation equals its number of
internal blow-up centers `r`. -/
theorem hasBoundaryComplexity_of_toricPresentation
    (T : P.boundaryIdeal.ToricPresentation (P.surface ↘ Spec (.of k)) b i r) :
    P.boundaryIdeal.HasBoundaryComplexity r :=
  T.hasBoundaryComplexity

/-- If a `CyclePair` admits a toric presentation whose center rays span `ℚ ⊗[ℤ] N`, then its
boundary orthogonal complement `D^⊥ ⊆ Pic(Y)` has rank `r - 2`. -/
theorem finrank_boundaryOrthogonal_of_toricPresentation
    (T : P.boundaryIdeal.ToricPresentation (P.surface ↘ Spec (.of k)) b i r)
    (hspan : Submodule.span ℚ
      (Set.range fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] (T.rays j).primitiveGenerator) = ⊤) :
    Module.finrank ℤ P.boundaryOrthogonal = r - 2 :=
  T.finrank_boundaryOrthogonal_of_span_baseChange hspan

/-- **Rank formula for nef square-zero cycle pairs.** If a nef square-zero `CyclePair` with `n`
boundary components admits a toric presentation whose center rays span `ℚ ⊗[ℤ] N`, then
`rank D^⊥ = 10 - n`. -/
theorem finrank_boundaryOrthogonal_of_isNefSquareZero
    (T : P.boundaryIdeal.ToricPresentation (P.surface ↘ Spec (.of k)) b i r)
    (h : P.IsNefSquareZero)
    (hspan : Submodule.span ℚ
      (Set.range fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] (T.rays j).primitiveGenerator) = ⊤) :
    Module.finrank ℤ P.boundaryOrthogonal = 10 - n := by
  rw [P.finrank_boundaryOrthogonal_of_toricPresentation T hspan,
    P.toricPresentation_length_eq_twelve_sub T h]
  omega

/-- A `CyclePair` admitting a toric presentation with at most one internal blow-up center (`r ≤ 1`)
has trivial boundary orthogonal complement `D^⊥ = ⊥`. -/
theorem boundaryOrthogonal_eq_bot_of_toricPresentation_le_one
    (T : P.boundaryIdeal.ToricPresentation (P.surface ↘ Spec (.of k)) b i r) (hr : r ≤ 1) :
    P.boundaryOrthogonal = ⊥ :=
  T.boundaryOrthogonal_eq_bot_of_card_le_one hr

/-- A `CyclePair` admitting a toric presentation with at most one internal blow-up center (`r ≤ 1`)
is root-free (contains no internal `(-2)`-curves). -/
theorem isRootFree_of_toricPresentation_le_one
    (T : P.boundaryIdeal.ToricPresentation (P.surface ↘ Spec (.of k)) b i r) (hr : r ≤ 1) :
    P.IsRootFree :=
  P.isRootFree_of_boundaryOrthogonal_eq_bot
    (P.boundaryOrthogonal_eq_bot_of_toricPresentation_le_one T hr)

/-- The boundary orthogonal complement `D^⊥ ⊆ Pic(Y)` of a `CyclePair` packaged as a
`TauCeti.IntegralLattice`. -/
def boundaryOrthogonalLattice :
    TauCeti.IntegralLattice (ℚ ⊗[ℤ] P.boundaryOrthogonal) :=
  letI : Module.Free ℤ (Additive (LineBundleClass P.surface)) := P.free_picard
  letI : Module.Finite ℤ (Additive (LineBundleClass P.surface)) := P.finite_picard
  TauCeti.IntegralLattice.ofIntegralForm
    ((Chow.intersectionBilinForm k P.surface).restrict P.boundaryOrthogonal)
    ((Chow.isSymm_intersectionBilinForm k P.surface).restrict P.boundaryOrthogonal)

/-- The boundary orthogonal integral lattice `D^⊥` of every `CyclePair` is even. -/
theorem isEven_boundaryOrthogonalLattice : P.boundaryOrthogonalLattice.IsEven := by
  let : Module.Free ℤ (Additive (LineBundleClass P.surface)) := P.free_picard
  let : Module.Finite ℤ (Additive (LineBundleClass P.surface)) := P.finite_picard
  let B := (Chow.intersectionBilinForm k P.surface).restrict P.boundaryOrthogonal
  have hB : B.IsSymm := (Chow.isSymm_intersectionBilinForm k P.surface).restrict _
  rw [TauCeti.IntegralLattice.isEven_iff_of_integralForm_equiv P.boundaryOrthogonalLattice B
    (TauCeti.IntegralLattice.ofIntegralForm.carrierEquiv B hB)
    (fun x ↦ TauCeti.IntegralLattice.ofIntegralForm.integralForm_carrierEquiv B hB x x)]
  intro x
  exact P.even_self_intersection_of_mem_boundaryOrthogonal x.property

/-- **Integral-lattice ordered-form isometry (Roadmap §7.2).** Given a toric presentation of a
`CyclePair` whose center rays are ordered clockwise along a positively oriented cyclic ray
numbering `u`, `-D^⊥` is isometric as a `TauCeti.IntegralLattice` to Tau Ceti's
`LinearMap.BilinForm.orderedFormLattice` on `ker V`. -/
def negBoundaryOrthogonalLatticeIsometry_orderedForm
    (T : P.boundaryIdeal.ToricPresentation (P.surface ↘ Spec (.of k)) b i r)
    {m : ℕ} [NeZero m] (u : ZMod m ≃ T.fan.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : T.fan.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    (i₀ : ZMod m)
    (hs : Monotone ((TauCeti.zmodTorsorClockwiseEquiv i₀).symm ∘ u.symm ∘ T.rays)) :
    TauCeti.IntegralLattice.Isometry (-P.boundaryOrthogonalLattice)
      (LinearMap.BilinForm.orderedFormLattice b.det.toMultilinearMap.toBilinMap
        (b.det.isAlt_toBilinMap : LinearMap.BilinForm.IsAlt _)
        (Fan.Ray.primitiveGenerator (Phi := T.fan) ∘ T.rays)) :=
  letI : Module.Free ℤ (Additive (LineBundleClass P.surface)) := P.free_picard
  letI : Module.Finite ℤ (Additive (LineBundleClass P.surface)) := P.finite_picard
  let B := (Chow.intersectionBilinForm k P.surface).restrict P.boundaryOrthogonal
  let hB : B.IsSymm := (Chow.isSymm_intersectionBilinForm k P.surface).restrict _
  let hω : LinearMap.BilinForm.IsAlt b.det.toMultilinearMap.toBilinMap := b.det.isAlt_toBilinMap
  let e := ((TauCeti.IntegralLattice.ofIntegralForm.carrierEquiv B hB).symm.trans
    T.boundaryOrthogonalEquivRelation).trans
    (LinearMap.BilinForm.orderedFormLatticeCarrierEquiv b.det.toMultilinearMap.toBilinMap hω
      (Fan.Ray.primitiveGenerator (Phi := T.fan) ∘ T.rays))
  TauCeti.IntegralLattice.Isometry.ofCarrierEquiv (L := -P.boundaryOrthogonalLattice) e
    fun x y ↦ by
      obtain ⟨p, rfl⟩ := (TauCeti.IntegralLattice.ofIntegralForm.carrierEquiv B hB).surjective x
      obtain ⟨q, rfl⟩ := (TauCeti.IntegralLattice.ofIntegralForm.carrierEquiv B hB).surjective y
      have he (z : P.boundaryOrthogonal) :
          e (TauCeti.IntegralLattice.ofIntegralForm.carrierEquiv B hB z) =
            LinearMap.BilinForm.orderedFormLatticeCarrierEquiv
              b.det.toMultilinearMap.toBilinMap hω
              (Fan.Ray.primitiveGenerator (Phi := T.fan) ∘ T.rays)
              (T.boundaryOrthogonalEquivRelation z) := by
        change LinearMap.BilinForm.orderedFormLatticeCarrierEquiv
            b.det.toMultilinearMap.toBilinMap hω
            (Fan.Ray.primitiveGenerator (Phi := T.fan) ∘ T.rays)
            (T.boundaryOrthogonalEquivRelation
              ((TauCeti.IntegralLattice.ofIntegralForm.carrierEquiv B hB).symm
                (TauCeti.IntegralLattice.ofIntegralForm.carrierEquiv B hB z))) = _
        rw [LinearEquiv.symm_apply_apply]
      let L := LinearMap.BilinForm.orderedFormLattice b.det.toMultilinearMap.toBilinMap hω
        (Fan.Ray.primitiveGenerator (Phi := T.fan) ∘ T.rays)
      exact (congrArg₂ (fun u v ↦ L.integralForm u v) (he p) (he q)).trans
        ((LinearMap.BilinForm.integralForm_orderedFormLatticeCarrierEquiv
          b.det.toMultilinearMap.toBilinMap hω
          (Fan.Ray.primitiveGenerator (Phi := T.fan) ∘ T.rays)
          (T.boundaryOrthogonalEquivRelation p) (T.boundaryOrthogonalEquivRelation q)).trans
          ((T.orderedForm_boundaryOrthogonalEquivRelation u hu i₀ hs p q).trans
            ((congrArg Neg.neg
              (TauCeti.IntegralLattice.ofIntegralForm.integralForm_carrierEquiv
                B hB p q).symm).trans
              (TauCeti.IntegralLattice.integralForm_neg_apply
                P.boundaryOrthogonalLattice _ _).symm)))

end QPainleve.CyclePair
