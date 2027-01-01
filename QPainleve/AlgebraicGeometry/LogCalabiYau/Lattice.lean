/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LogCalabiYau.Numerics
public import QPainleve.AlgebraicGeometry.LogCalabiYau.Torelli.Action
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.PicardLattice
public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Quotient
public import TauCeti.LinearAlgebra.IntegralLattice.Rationalization
public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Quotient
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

import QPainleve.AlgebraicGeometry.Blowup.Tower.ResidueDegree
import QPainleve.AlgebraicGeometry.Chow.Isomorphism
import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Basic
import QPainleve.Geometry.Toric.Algebraic.Surface.Hirzebruch.Minimal.Picard
import QPainleve.LinearAlgebra.BilinearForm.Isometry
import QPainleve.LinearAlgebra.IntegralLattice.SquareZeroCycle.Even
import TauCeti.LinearAlgebra.IntegralLattice.Gram
import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Rank

/-!
# Integral-lattice theory of log Calabi–Yau cycle pairs

Packages the Picard intersection lattice `Pic(Y)` (reusing Tau Ceti's
`TauCeti.AlgebraicGeometry.Chow.picardLattice`) and the boundary orthogonal complement
`D^⊥ ⊆ Pic(Y)` of a `CyclePair` as `TauCeti.IntegralLattice`s, establishing their signature,
unimodularity, and nef square-zero cycle invariants (following Looijenga and Friedman):

* `Pic(Y)` is a unimodular integral lattice of rank `10 - D²` and signature `(1, 0, 9 - D²)`
  (rank `10` and signature `(1, 0, 9)` when `D² = 0`).
* `D^⊥` is an even integral lattice.
* Whenever `D² < 8` (in particular whenever `P` is nef square-zero), the total boundary class
  `δ = [D]` is automatically primitive in `Pic(Y)`.
* Every nef square-zero `CyclePair` defines a `TauCeti.IntegralLattice.SquareZeroCycle` inside
  `P.picardLattice`, yielding linear independence of the boundary classes `[D_0], …, [D_{n-1}]`,
  the bound `n ≤ 9`, the unconditional orthogonal rank formula `rank D^⊥ = 10 - n`, the equality
  `D^⊥ = ℤ · [D]` for `n = 9`, the saturation index divisibility `s² ∣ n` (with `s = 3` for
  `n = 9`), and the evenness, negative definiteness, and rank `9 - n` of the reduced orthogonal
  lattice `R = D^⊥ / ℤδ`.

## Main declarations

* `QPainleve.CyclePair.picardLattice`, `QPainleve.CyclePair.picardLatticeCarrierEquiv`,
  `QPainleve.CyclePair.pairIsoPicardLatticeIsometry`,
  `QPainleve.CyclePair.isUnimodular_picardLattice`,
  `QPainleve.CyclePair.sigPos_picardLattice`,
  `QPainleve.CyclePair.signature_picardLattice`,
  `QPainleve.CyclePair.signature_picardLattice_eq_of_pairIso`,
  `QPainleve.CyclePair.signature_picardLattice_of_isNefSquareZero`,
  `QPainleve.CyclePair.finrank_picardLattice_add_boundary_self`, and
  `QPainleve.CyclePair.finrank_picardLattice_of_isNefSquareZero`: the unimodular Picard integral
  lattice of a `CyclePair` and its signature.
* `QPainleve.CyclePair.boundaryOrthogonalLattice`,
  `QPainleve.CyclePair.boundaryOrthogonalLatticeCarrierEquiv`,
  `QPainleve.CyclePair.pairIsoBoundaryOrthogonalLatticeIsometry`,
  `QPainleve.CyclePair.signature_boundaryOrthogonalLattice_eq_of_pairIso`, and
  `QPainleve.CyclePair.isEven_boundaryOrthogonalLattice`: the even integral lattice `D^⊥`.
* `QPainleve.CyclePair.isPrimitive_boundaryLineBundleClass_of_square_lt_eight` and
  `QPainleve.CyclePair.isPrimitive_boundaryLineBundleClass_of_isNefSquareZero`: automatic
  primitivity of `[D]` when `D² < 8`.
* `QPainleve.CyclePair.squareZeroCycle` and `QPainleve.CyclePair.squareZeroCycleOfPrimitive`:
  package a nef square-zero boundary as a `TauCeti.IntegralLattice.SquareZeroCycle`.
* `QPainleve.CyclePair.linearIndependent_boundaryPrime_of_isNefSquareZero`,
  `QPainleve.CyclePair.le_nine_of_isNefSquareZero`,
  `QPainleve.CyclePair.finrank_boundaryOrthogonal_of_isNefSquareZero`,
  `QPainleve.CyclePair.boundaryOrthogonal_eq_span_boundary_of_isNefSquareZero_of_eq_nine`,
  `QPainleve.CyclePair.saturationIndex_sq_dvd_of_isNefSquareZero`,
  `QPainleve.CyclePair.saturationIndex_eq_one_of_isNefSquareZero_of_squarefree`,
  `QPainleve.CyclePair.saturationIndex_eq_three_of_isNefSquareZero_of_eq_nine`,
  `QPainleve.CyclePair.reducedBoundaryOrthogonalLattice`,
  `QPainleve.CyclePair.finrank_reducedBoundaryOrthogonalLattice`,
  `QPainleve.CyclePair.isNegDef_reducedBoundaryOrthogonalLattice`,
  `QPainleve.CyclePair.signature_reducedBoundaryOrthogonalLattice`, and
  `QPainleve.CyclePair.isEven_reducedBoundaryOrthogonalLattice`:
  integral-lattice invariants of nef square-zero cycle pairs.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open TauCeti.AlgebraicGeometry.BlowupTower
open scoped TensorProduct

namespace QPainleve.CyclePair

universe u

section General

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} [NeZero n] (P : CyclePair k n)

/-- The Picard group `Pic(Y)` of a `CyclePair` equipped with its intersection pairing, packaged as
Tau Ceti's `TauCeti.AlgebraicGeometry.Chow.picardLattice`. -/
def picardLattice :
    TauCeti.IntegralLattice (ℚ ⊗[ℤ] Additive (LineBundleClass P.surface)) :=
  letI : Module.Free ℤ (Additive (LineBundleClass P.surface)) := P.free_picard
  letI : Module.Finite ℤ (Additive (LineBundleClass P.surface)) := P.finite_picard
  Chow.picardLattice k
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (P.surface ↘ Spec (CommRingCat.of k)) (n := 2)).le

/-- The canonical equivalence identifying `Pic(Y)` with the carrier of `P.picardLattice`. -/
def picardLatticeCarrierEquiv :
    Additive (LineBundleClass P.surface) ≃ₗ[ℤ] P.picardLattice :=
  letI : Module.Free ℤ (Additive (LineBundleClass P.surface)) := P.free_picard
  letI : Module.Finite ℤ (Additive (LineBundleClass P.surface)) := P.finite_picard
  Chow.picardLatticeCarrierEquiv k
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (P.surface ↘ Spec (CommRingCat.of k)) (n := 2)).le

/-- The integral form on `P.picardLattice` agrees with `Chow.intersectionBilinForm` under
`picardLatticeCarrierEquiv`. -/
@[simp]
theorem integralForm_picardLatticeCarrierEquiv (x y : Additive (LineBundleClass P.surface)) :
    P.picardLattice.integralForm (P.picardLatticeCarrierEquiv x) (P.picardLatticeCarrierEquiv y) =
      Chow.intersectionBilinForm k P.surface x y := by
  let : Module.Free ℤ (Additive (LineBundleClass P.surface)) := P.free_picard
  let : Module.Finite ℤ (Additive (LineBundleClass P.surface)) := P.finite_picard
  exact (Chow.integralForm_picardLatticeCarrierEquiv k
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (P.surface ↘ Spec (CommRingCat.of k)) (n := 2)).le x y).trans
    (Chow.intersectionBilinForm_apply k P.surface x y).symm

/-- The Picard integral lattice of a `CyclePair` is unimodular. -/
theorem isUnimodular_picardLattice : P.picardLattice.IsUnimodular := by
  let eIso : (Chow.intersectionBilinForm k P.surface).IsometryEquiv P.picardLattice.integralForm :=
    { toLinearEquiv := P.picardLatticeCarrierEquiv
      map_app' := fun x y ↦ P.integralForm_picardLatticeCarrierEquiv x y }
  have hperf : P.picardLattice.integralForm.IsPerfPair :=
    eIso.isPerfPair_iff.mp P.isPerfPair_intersectionBilinForm
  have hbij : Function.Bijective P.picardLattice.integralForm :=
    LinearMap.IsPerfPair.bijective_left P.picardLattice.integralForm
  let : P.picardLattice.IsNondegenerate :=
    ⟨P.picardLattice.nondegenerate_integralForm_iff.mp
      (P.picardLattice.isSymm_integralForm.isRefl.nondegenerate_iff_separatingLeft.mpr
        (LinearMap.separatingLeft_iff_injective.mpr hbij.injective))⟩
  exact P.picardLattice.isUnimodular_iff_integralForm_bijective.mpr hbij

/-- The Picard integral lattice of a `CyclePair` is nondegenerate. -/
theorem isNondegenerate_picardLattice : P.picardLattice.IsNondegenerate :=
  ⟨P.isUnimodular_picardLattice.nondegenerate⟩

/-- Noether's formula for the Picard integral lattice: `rank P.picardLattice + D² = 10`. -/
theorem finrank_picardLattice_add_boundary_self :
    (Module.finrank ℤ P.picardLattice : ℤ) +
      Chow.classIntersectionNumber k P.surface
        P.boundaryLineBundleClass P.boundaryLineBundleClass = 10 := by
  rw [P.picardLatticeCarrierEquiv.symm.finrank_eq]
  exact P.finrank_picard_add_boundary_self

/-- The Picard integral lattice of a nef square-zero `CyclePair` has rank `10`. -/
theorem finrank_picardLattice_of_isNefSquareZero (h : P.IsNefSquareZero) :
    Module.finrank ℤ P.picardLattice = 10 := by
  have hnoether := P.finrank_picardLattice_add_boundary_self
  rw [h.self_intersection_eq_zero, add_zero] at hnoether
  exact_mod_cast hnoether

/-- **Hodge index theorem for `CyclePair.picardLattice`.** The Picard
integral lattice of every `CyclePair` over an algebraically closed field has positive index `1`. -/
theorem sigPos_picardLattice : P.picardLattice.sigPos = 1 := by
  let S := Spec (CommRingCat.of k)
  let : Module.Free ℤ (Additive (LineBundleClass P.surface)) := P.free_picard
  let : Module.Finite ℤ (Additive (LineBundleClass P.surface)) := P.finite_picard
  let : IsRegular P.surface := IsRegular.of_smooth (P.surface ↘ S)
  let hdimP := (topologicalKrullDim_eq_of_smoothOfRelativeDimension (P.surface ↘ S) (n := 2)).le
  -- Resolve the rational surface `P.surface` and `ℙ²` by a common closed-point blow-up tower.
  obtain ⟨m, r, V, W, T, U, e, hT, hU, he⟩ :=
    P.surface.exists_common_pointBlowup_resolution_projectivePlane k
  let : V.Over S := ⟨T.toBase ≫ P.surface ↘ S⟩
  let : W.Over S := ⟨U.toBase ≫ (Proj (SymmetricAlgebra.homogeneousSubmodule k (Fin 3 → k)) ↘ S)⟩
  let : T.toBase.IsOver S := ⟨rfl⟩
  let : U.toBase.IsOver S := ⟨rfl⟩
  let : SmoothOfRelativeDimension 2 (V ↘ S) := hT.smoothOfRelativeDimension (P.surface ↘ S)
  let : SmoothOfRelativeDimension 2 (W ↘ S) := hU.smoothOfRelativeDimension _
  let : IsIntegral V := hT.isIntegral (P.surface ↘ S)
  let : IsIntegral W := hU.isIntegral
    (Proj (SymmetricAlgebra.homogeneousSubmodule k (Fin 3 → k)) ↘ S)
  let : e.hom.IsOver S := ⟨he⟩
  let hVdim : topologicalKrullDim V ≤ 2 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (V ↘ S) (n := 2)).le
  let hWdim : topologicalKrullDim W ≤ 2 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (W ↘ S) (n := 2)).le
  let hP2 : Module.finrank k (Fin 3 → k) = 3 := by simp
  let : IsRegular (Proj (SymmetricAlgebra.homogeneousSubmodule k (Fin 3 → k))) :=
    IsRegular.of_smooth
      (Proj (SymmetricAlgebra.homogeneousSubmodule k (Fin 3 → k)) ↘ S)
  let : Module.Free ℤ (Additive (LineBundleClass
      (Proj (SymmetricAlgebra.homogeneousSubmodule k (Fin 3 → k))))) :=
    moduleFree_picard_proj (k := k) (V := Fin 3 → k) (by omega)
  let : Module.Finite ℤ (Additive (LineBundleClass
      (Proj (SymmetricAlgebra.homogeneousSubmodule k (Fin 3 → k))))) :=
    moduleFinite_picard_proj (k := k) (V := Fin 3 → k) (by omega)
  -- Each point blow-up preserves `sigPos`; compute `sigPos` on both sides of `V ≅ W`.
  let hTreg := hT.isRegularPointTower (P.surface ↘ S)
  let hUreg := hU.isRegularPointTower
    (Proj (SymmetricAlgebra.homogeneousSubmodule k (Fin 3 → k)) ↘ S)
  have hsigT := Chow.signature_picardLatticeTower hTreg hdimP hVdim
    (fun i ↦ hTreg.centreResidueDegree_eq_one_of_isAlgClosed k i)
  have hsigU := Chow.signature_picardLatticeTower hUreg
    (topologicalKrullDim_proj_le_of_finrank_eq_succ hP2) hWdim
    (fun i ↦ hUreg.centreResidueDegree_eq_one_of_isAlgClosed k i)
  have hsigP2 := Chow.signature_picardLattice_projectivePlane hP2
  rw [Chow.picardLatticeProjectivePlane_eq hP2] at hsigP2
  -- Transport the Picard lattice isometry across `e : V ≅ W`.
  let isoVW : (Chow.picardLatticeTower k hTreg hVdim).Isometry
      (Chow.picardLatticeTower k hUreg hWdim) :=
    let cV := Chow.picardLatticeTowerCarrierEquiv k hTreg hVdim
    let cW := Chow.picardLatticeTowerCarrierEquiv k hUreg hWdim
    let f : Chow.picardLatticeTower k hTreg hVdim ≃ₗ[ℤ]
        Chow.picardLatticeTower k hUreg hWdim :=
      cV.symm.trans ((LineBundleClass.pullbackEquiv e).toAdditive.toIntLinearEquiv.trans cW)
    TauCeti.IntegralLattice.Isometry.ofCarrierEquiv
      (L := Chow.picardLatticeTower k hTreg hVdim) f fun x y ↦ by
      obtain ⟨a, rfl⟩ := cV.surjective x
      obtain ⟨b, rfl⟩ := cV.surjective y
      simp only [f, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        AddEquiv.coe_toIntLinearEquiv, MulEquiv.toAdditive_apply_apply,
        LineBundleClass.pullbackEquiv_apply]
      rw [Chow.integralForm_picardLatticeTowerCarrierEquiv,
        Chow.integralForm_picardLatticeTowerCarrierEquiv]
      exact Chow.classIntersectionNumber_pullback_of_isIso (k := k) e.hom a.toMul b.toMul
  have hposEq : (Chow.picardLatticeTower k hTreg hVdim).sigPos =
      (Chow.picardLatticeTower k hUreg hWdim).sigPos := isoVW.sigPos_eq
  have hposT : (Chow.picardLatticeTower k hTreg hVdim).sigPos = P.picardLattice.sigPos :=
    congrArg Prod.fst hsigT
  have hposU : (Chow.picardLatticeTower k hUreg hWdim).sigPos = 1 :=
    (congrArg Prod.fst hsigU).trans (congrArg Prod.fst hsigP2)
  exact hposT.symm.trans (hposEq.trans hposU)

/-- **Signature of the Picard integral lattice.** For every `CyclePair`,
`P.picardLattice` has signature `(1, 0, rank Pic(Y) - 1)`. -/
theorem signature_picardLattice :
    P.picardLattice.signature = (1, 0, Module.finrank ℤ P.picardLattice - 1) := by
  have hpos : P.picardLattice.sigPos = 1 := P.sigPos_picardLattice
  have hnull : P.picardLattice.sigNull = 0 :=
    P.picardLattice.sigNull_eq_zero_iff_nondegenerate.mpr
      P.isUnimodular_picardLattice.nondegenerate
  have hsum := P.picardLattice.signature_sum_eq_finrank
  rw [← P.picardLattice.finrank_carrier, hpos, hnull, add_zero] at hsum
  exact Prod.ext hpos (Prod.ext hnull (by dsimp only; omega))

/-- **Signature of a nef square-zero cycle pair.** The Picard integral lattice of
every nef square-zero `CyclePair` has signature `(1, 0, 9)`. -/
theorem signature_picardLattice_of_isNefSquareZero (h : P.IsNefSquareZero) :
    P.picardLattice.signature = (1, 0, 9) := by
  rw [P.signature_picardLattice, P.finrank_picardLattice_of_isNefSquareZero h]

/-- A surface-pair isomorphism `P.pair ≅ Q.pair` induces an integral-lattice isometry
`Q.picardLattice ≃ P.picardLattice` via Picard pullback. -/
def pairIsoPicardLatticeIsometry {Q : CyclePair k n} (e : P.pair ≅ Q.pair) :
    Q.picardLattice.Isometry P.picardLattice :=
  TauCeti.IntegralLattice.Isometry.ofCarrierEquiv (L := Q.picardLattice)
    ((Q.picardLatticeCarrierEquiv.symm.trans
      (Chow.picardPullbackIsometry k (SurfacePair.surfaceIso e)).toLinearEquiv).trans
      P.picardLatticeCarrierEquiv)
    fun x y ↦ by
      obtain ⟨a, rfl⟩ := Q.picardLatticeCarrierEquiv.surjective x
      obtain ⟨b, rfl⟩ := Q.picardLatticeCarrierEquiv.surjective y
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        P.integralForm_picardLatticeCarrierEquiv, Q.integralForm_picardLatticeCarrierEquiv]
      exact (Chow.picardPullbackIsometry k (SurfacePair.surfaceIso e)).map_app b a

/-- Evaluating `pairIsoPicardLatticeIsometry` on a carrier element acts by Picard pullback. -/
@[simp]
theorem pairIsoPicardLatticeIsometry_apply {Q : CyclePair k n} (e : P.pair ≅ Q.pair)
    (a : Additive (LineBundleClass Q.surface)) :
    P.pairIsoPicardLatticeIsometry e (Q.picardLatticeCarrierEquiv a) =
      P.picardLatticeCarrierEquiv
        (Additive.ofMul (LineBundleClass.pullback (SurfacePair.surfaceIso e).hom a.toMul)) := by
  simp [pairIsoPicardLatticeIsometry, Chow.picardPullbackIsometry_apply]

/-- The identity pair isomorphism induces the identity isometry on `P.picardLattice`. -/
@[simp]
theorem pairIsoPicardLatticeIsometry_refl :
    P.pairIsoPicardLatticeIsometry (Iso.refl P.pair) =
      TauCeti.IntegralLattice.Isometry.refl P.picardLattice := by
  apply TauCeti.IntegralLattice.Isometry.carrierEquiv_injective
  ext x
  obtain ⟨a, rfl⟩ := P.picardLatticeCarrierEquiv.surjective x
  simp [TauCeti.IntegralLattice.Isometry.coe_carrierEquiv_apply]

/-- Composing pair isomorphisms composes their Picard lattice isometries contravariantly. -/
theorem pairIsoPicardLatticeIsometry_trans {Q R : CyclePair k n}
    (e : P.pair ≅ Q.pair) (f : Q.pair ≅ R.pair) :
    P.pairIsoPicardLatticeIsometry (e ≪≫ f) =
      (Q.pairIsoPicardLatticeIsometry f).trans (P.pairIsoPicardLatticeIsometry e) := by
  apply TauCeti.IntegralLattice.Isometry.carrierEquiv_injective
  ext x
  obtain ⟨a, rfl⟩ := R.picardLatticeCarrierEquiv.surjective x
  simp [TauCeti.IntegralLattice.Isometry.coe_carrierEquiv_apply, LineBundleClass.pullback_comp]

/-- Inverting a pair isomorphism inverts its induced Picard lattice isometry. -/
@[simp]
theorem pairIsoPicardLatticeIsometry_symm {Q : CyclePair k n} (e : P.pair ≅ Q.pair) :
    Q.pairIsoPicardLatticeIsometry e.symm = (P.pairIsoPicardLatticeIsometry e).symm := by
  apply TauCeti.IntegralLattice.Isometry.ext
  intro x
  have h := congrArg (fun φ : P.picardLattice.Isometry P.picardLattice ↦ φ x)
    (P.pairIsoPicardLatticeIsometry_trans e e.symm)
  rw [Iso.self_symm_id, pairIsoPicardLatticeIsometry_refl,
    TauCeti.IntegralLattice.Isometry.refl_apply,
    TauCeti.IntegralLattice.Isometry.trans_apply] at h
  exact (TauCeti.IntegralLattice.Isometry.symm_apply_apply _ _).symm.trans
    (congrArg (P.pairIsoPicardLatticeIsometry e).symm h.symm)

/-- The signature of `P.picardLattice` is invariant under surface-pair isomorphisms. -/
theorem signature_picardLattice_eq_of_pairIso {Q : CyclePair k n} (e : P.pair ≅ Q.pair) :
    P.picardLattice.signature = Q.picardLattice.signature :=
  (P.pairIsoPicardLatticeIsometry e).signature_eq.symm

/-- The boundary orthogonal complement `D^⊥ ⊆ Pic(Y)` of a `CyclePair` packaged as a
`TauCeti.IntegralLattice`. -/
def boundaryOrthogonalLattice :
    TauCeti.IntegralLattice (ℚ ⊗[ℤ] P.boundaryOrthogonal) :=
  letI : Module.Free ℤ (Additive (LineBundleClass P.surface)) := P.free_picard
  letI : Module.Finite ℤ (Additive (LineBundleClass P.surface)) := P.finite_picard
  TauCeti.IntegralLattice.ofIntegralForm
    ((Chow.intersectionBilinForm k P.surface).restrict P.boundaryOrthogonal)
    ((Chow.isSymm_intersectionBilinForm k P.surface).restrict P.boundaryOrthogonal)

/-- The canonical equivalence identifying `P.boundaryOrthogonal` with the carrier of
`P.boundaryOrthogonalLattice`. -/
def boundaryOrthogonalLatticeCarrierEquiv :
    P.boundaryOrthogonal ≃ₗ[ℤ] P.boundaryOrthogonalLattice :=
  letI : Module.Free ℤ (Additive (LineBundleClass P.surface)) := P.free_picard
  letI : Module.Finite ℤ (Additive (LineBundleClass P.surface)) := P.finite_picard
  TauCeti.IntegralLattice.ofIntegralForm.carrierEquiv
    ((Chow.intersectionBilinForm k P.surface).restrict P.boundaryOrthogonal)
    ((Chow.isSymm_intersectionBilinForm k P.surface).restrict P.boundaryOrthogonal)

/-- The integral form on `P.boundaryOrthogonalLattice` agrees with the restricted Picard
intersection form under `boundaryOrthogonalLatticeCarrierEquiv`. -/
@[simp]
theorem integralForm_boundaryOrthogonalLatticeCarrierEquiv (x y : P.boundaryOrthogonal) :
    P.boundaryOrthogonalLattice.integralForm
        (P.boundaryOrthogonalLatticeCarrierEquiv x)
        (P.boundaryOrthogonalLatticeCarrierEquiv y) =
      Chow.intersectionBilinForm k P.surface x.val y.val :=
  letI : Module.Free ℤ (Additive (LineBundleClass P.surface)) := P.free_picard
  letI : Module.Finite ℤ (Additive (LineBundleClass P.surface)) := P.finite_picard
  TauCeti.IntegralLattice.ofIntegralForm.integralForm_carrierEquiv
    ((Chow.intersectionBilinForm k P.surface).restrict P.boundaryOrthogonal)
    ((Chow.isSymm_intersectionBilinForm k P.surface).restrict P.boundaryOrthogonal) x y

/-- The boundary orthogonal integral lattice `D^⊥` of every `CyclePair` is even. -/
theorem isEven_boundaryOrthogonalLattice : P.boundaryOrthogonalLattice.IsEven := by
  let B := (Chow.intersectionBilinForm k P.surface).restrict P.boundaryOrthogonal
  rw [TauCeti.IntegralLattice.isEven_iff_of_integralForm_equiv P.boundaryOrthogonalLattice B
    P.boundaryOrthogonalLatticeCarrierEquiv
    (fun x ↦ P.integralForm_boundaryOrthogonalLatticeCarrierEquiv x x)]
  intro x
  exact P.even_self_intersection_of_mem_boundaryOrthogonal x.property

/-- A surface-pair isomorphism `P.pair ≅ Q.pair` induces an integral-lattice isometry
`Q.boundaryOrthogonalLattice ≃ P.boundaryOrthogonalLattice` via Picard pullback. -/
def pairIsoBoundaryOrthogonalLatticeIsometry {Q : CyclePair k n} (e : P.pair ≅ Q.pair) :
    Q.boundaryOrthogonalLattice.Isometry P.boundaryOrthogonalLattice :=
  let φ := P.toNumberedSurfacePair.pairIsoBoundaryOrthogonalIsometry Q.toNumberedSurfacePair e
  TauCeti.IntegralLattice.Isometry.ofCarrierEquiv (L := Q.boundaryOrthogonalLattice)
    ((Q.boundaryOrthogonalLatticeCarrierEquiv.symm.trans φ.toLinearEquiv).trans
      P.boundaryOrthogonalLatticeCarrierEquiv)
    fun x y ↦ by
      obtain ⟨a, rfl⟩ := Q.boundaryOrthogonalLatticeCarrierEquiv.surjective x
      obtain ⟨b, rfl⟩ := Q.boundaryOrthogonalLatticeCarrierEquiv.surjective y
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        P.integralForm_boundaryOrthogonalLatticeCarrierEquiv,
        Q.integralForm_boundaryOrthogonalLatticeCarrierEquiv]
      exact φ.map_app b a

/-- Evaluating `pairIsoBoundaryOrthogonalLatticeIsometry` on a carrier element agrees with
`NumberedSurfacePair.pairIsoBoundaryOrthogonalIsometry`. -/
@[simp]
theorem pairIsoBoundaryOrthogonalLatticeIsometry_apply {Q : CyclePair k n} (e : P.pair ≅ Q.pair)
    (a : Q.boundaryOrthogonal) :
    P.pairIsoBoundaryOrthogonalLatticeIsometry e (Q.boundaryOrthogonalLatticeCarrierEquiv a) =
      P.boundaryOrthogonalLatticeCarrierEquiv
        (P.toNumberedSurfacePair.pairIsoBoundaryOrthogonalIsometry
          Q.toNumberedSurfacePair e a) := by
  simp [pairIsoBoundaryOrthogonalLatticeIsometry]

/-- The identity pair isomorphism induces the identity isometry on `P.boundaryOrthogonalLattice`. -/
@[simp]
theorem pairIsoBoundaryOrthogonalLatticeIsometry_refl :
    P.pairIsoBoundaryOrthogonalLatticeIsometry (Iso.refl P.pair) =
      TauCeti.IntegralLattice.Isometry.refl P.boundaryOrthogonalLattice := by
  apply TauCeti.IntegralLattice.Isometry.carrierEquiv_injective
  ext x
  obtain ⟨a, rfl⟩ := P.boundaryOrthogonalLatticeCarrierEquiv.surjective x
  simp [TauCeti.IntegralLattice.Isometry.coe_carrierEquiv_apply]

/-- Composing pair isomorphisms composes their boundary-orthogonal lattice isometries
contravariantly. -/
theorem pairIsoBoundaryOrthogonalLatticeIsometry_trans {Q R : CyclePair k n}
    (e : P.pair ≅ Q.pair) (f : Q.pair ≅ R.pair) :
    P.pairIsoBoundaryOrthogonalLatticeIsometry (e ≪≫ f) =
      (Q.pairIsoBoundaryOrthogonalLatticeIsometry f).trans
        (P.pairIsoBoundaryOrthogonalLatticeIsometry e) := by
  apply TauCeti.IntegralLattice.Isometry.carrierEquiv_injective
  ext x
  obtain ⟨a, rfl⟩ := R.boundaryOrthogonalLatticeCarrierEquiv.surjective x
  simp [TauCeti.IntegralLattice.Isometry.coe_carrierEquiv_apply,
    NumberedSurfacePair.pairIsoBoundaryOrthogonalIsometry_trans]

/-- Inverting a pair isomorphism inverts its induced boundary-orthogonal lattice isometry. -/
@[simp]
theorem pairIsoBoundaryOrthogonalLatticeIsometry_symm {Q : CyclePair k n} (e : P.pair ≅ Q.pair) :
    Q.pairIsoBoundaryOrthogonalLatticeIsometry e.symm =
      (P.pairIsoBoundaryOrthogonalLatticeIsometry e).symm := by
  apply TauCeti.IntegralLattice.Isometry.ext
  intro x
  have h := congrArg
    (fun φ : P.boundaryOrthogonalLattice.Isometry P.boundaryOrthogonalLattice ↦ φ x)
    (P.pairIsoBoundaryOrthogonalLatticeIsometry_trans e e.symm)
  rw [Iso.self_symm_id, pairIsoBoundaryOrthogonalLatticeIsometry_refl,
    TauCeti.IntegralLattice.Isometry.refl_apply,
    TauCeti.IntegralLattice.Isometry.trans_apply] at h
  exact (TauCeti.IntegralLattice.Isometry.symm_apply_apply _ _).symm.trans
    (congrArg (P.pairIsoBoundaryOrthogonalLatticeIsometry e).symm h.symm)

/-- The signature of `P.boundaryOrthogonalLattice` is invariant under surface-pair
isomorphisms. -/
theorem signature_boundaryOrthogonalLattice_eq_of_pairIso {Q : CyclePair k n}
    (e : P.pair ≅ Q.pair) :
    P.boundaryOrthogonalLattice.signature = Q.boundaryOrthogonalLattice.signature :=
  (P.pairIsoBoundaryOrthogonalLatticeIsometry e).signature_eq.symm

/-- Package a nef square-zero `CyclePair` with primitive boundary class as a
`TauCeti.IntegralLattice.SquareZeroCycle` inside `P.picardLattice`. -/
def squareZeroCycleOfPrimitive (h : P.IsNefSquareZero)
    (hprim : TauCeti.IsPrimitive (Additive.ofMul P.boundaryLineBundleClass)) :
    TauCeti.IntegralLattice.SquareZeroCycle P.picardLattice n where
  comp j := P.picardLatticeCarrierEquiv
    (Additive.ofMul (LineBundleClass.primeDivisorClass (P.boundaryPrime j)))
  integralForm_comp i j := by
    rw [P.integralForm_picardLatticeCarrierEquiv]
    simpa only [Chow.intersectionBilinForm_apply, toMul_ofMul] using
      P.classIntersectionNumber_boundaryPrime h i j
  isPrimitive_sum := by
    rw [← map_sum, ← P.ofMul_boundaryLineBundleClass_eq_sum]
    exact P.picardLatticeCarrierEquiv.isPrimitive_iff.mpr hprim

/-- The `j`-th component of `squareZeroCycleOfPrimitive` is the image of `[D_j]` in
`P.picardLattice`. -/
@[simp]
theorem squareZeroCycleOfPrimitive_comp (h : P.IsNefSquareZero)
    (hprim : TauCeti.IsPrimitive (Additive.ofMul P.boundaryLineBundleClass)) (j : ZMod n) :
    (P.squareZeroCycleOfPrimitive h hprim).comp j =
      P.picardLatticeCarrierEquiv
        (Additive.ofMul (LineBundleClass.primeDivisorClass (P.boundaryPrime j))) :=
  (rfl)

/-- The null class of `squareZeroCycleOfPrimitive` is the image of `[D]` in `P.picardLattice`. -/
@[simp]
theorem squareZeroCycleOfPrimitive_nullClass (h : P.IsNefSquareZero)
    (hprim : TauCeti.IsPrimitive (Additive.ofMul P.boundaryLineBundleClass)) :
    (P.squareZeroCycleOfPrimitive h hprim).nullClass =
      P.picardLatticeCarrierEquiv (Additive.ofMul P.boundaryLineBundleClass) := by
  rw [TauCeti.IntegralLattice.SquareZeroCycle.nullClass_def]
  simp only [squareZeroCycleOfPrimitive_comp, ← map_sum, ← P.ofMul_boundaryLineBundleClass_eq_sum]

/-- Membership in `(P.squareZeroCycleOfPrimitive h hprim).cycleOrthogonal` corresponds to
membership in `P.boundaryOrthogonal` under `P.picardLatticeCarrierEquiv`. -/
theorem picardLatticeCarrierEquiv_mem_cycleOrthogonal_iff (h : P.IsNefSquareZero)
    (hprim : TauCeti.IsPrimitive (Additive.ofMul P.boundaryLineBundleClass))
    (x : Additive (LineBundleClass P.surface)) :
    P.picardLatticeCarrierEquiv x ∈ (P.squareZeroCycleOfPrimitive h hprim).cycleOrthogonal ↔
      x ∈ P.boundaryOrthogonal := by
  rw [P.mem_boundaryOrthogonal_iff,
    TauCeti.IntegralLattice.SquareZeroCycle.cycleOrthogonal_def,
    TauCeti.IntegralLattice.SquareZeroCycle.spanSubmodule_def,
    LinearMap.BilinForm.orthogonal, Submodule.mem_orthogonalBilin_span,
    Set.forall_mem_range]
  refine forall_congr' fun j ↦ ?_
  rw [squareZeroCycleOfPrimitive_comp, P.integralForm_picardLatticeCarrierEquiv]

/-- The canonical identification of `P.boundaryOrthogonal` with the cycle orthogonal submodule of
`P.squareZeroCycleOfPrimitive h hprim`. -/
def boundaryOrthogonalEquivSquareZeroCycle (h : P.IsNefSquareZero)
    (hprim : TauCeti.IsPrimitive (Additive.ofMul P.boundaryLineBundleClass)) :
    P.boundaryOrthogonal ≃ₗ[ℤ] (P.squareZeroCycleOfPrimitive h hprim).cycleOrthogonal :=
  P.picardLatticeCarrierEquiv.ofSubmodules P.boundaryOrthogonal
    (P.squareZeroCycleOfPrimitive h hprim).cycleOrthogonal
    (Submodule.ext fun y ↦ by
      obtain ⟨x, rfl⟩ := P.picardLatticeCarrierEquiv.surjective y
      rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
        P.picardLatticeCarrierEquiv_mem_cycleOrthogonal_iff])

end General

section UniverseZero

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} [NeZero n] (P : CyclePair k n)

/-- On any `CyclePair` with `D² < 8` (equivalently `rank Pic(Y) ≥ 3`), the total boundary class
`δ = [D]` is primitive in `Pic(Y)`. -/
theorem isPrimitive_boundaryLineBundleClass_of_square_lt_eight
    (h : Chow.classIntersectionNumber k P.surface
      P.boundaryLineBundleClass P.boundaryLineBundleClass < 8) :
    TauCeti.IsPrimitive (Additive.ofMul P.boundaryLineBundleClass) := by
  rw [P.boundaryLineBundleClass_eq_canonical_inv, ofMul_inv, TauCeti.isPrimitive_neg]
  exact P.surface.isPrimitive_canonicalBundle_of_square_lt_eight k
    (by rwa [P.classIntersectionNumber_canonical_self])

/-- On any nef square-zero `CyclePair`, the total boundary class `δ = [D]` is automatically
primitive in `Pic(Y)`. -/
theorem isPrimitive_boundaryLineBundleClass_of_isNefSquareZero (h : P.IsNefSquareZero) :
    TauCeti.IsPrimitive (Additive.ofMul P.boundaryLineBundleClass) :=
  P.isPrimitive_boundaryLineBundleClass_of_square_lt_eight
    (by rw [h.self_intersection_eq_zero]; norm_num)

/-- Package any nef square-zero `CyclePair` as a `TauCeti.IntegralLattice.SquareZeroCycle` inside
its unimodular Picard lattice `P.picardLattice`. -/
def squareZeroCycle (h : P.IsNefSquareZero) :
    TauCeti.IntegralLattice.SquareZeroCycle P.picardLattice n :=
  P.squareZeroCycleOfPrimitive h (P.isPrimitive_boundaryLineBundleClass_of_isNefSquareZero h)

/-- Unfolding `squareZeroCycle` in terms of `squareZeroCycleOfPrimitive`. -/
theorem squareZeroCycle_def (h : P.IsNefSquareZero) :
    P.squareZeroCycle h =
      P.squareZeroCycleOfPrimitive h (P.isPrimitive_boundaryLineBundleClass_of_isNefSquareZero h) :=
  (rfl)

@[simp]
theorem squareZeroCycle_comp (h : P.IsNefSquareZero) (j : ZMod n) :
    (P.squareZeroCycle h).comp j =
      P.picardLatticeCarrierEquiv
        (Additive.ofMul (LineBundleClass.primeDivisorClass (P.boundaryPrime j))) :=
  (rfl)

@[simp]
theorem squareZeroCycle_nullClass (h : P.IsNefSquareZero) :
    (P.squareZeroCycle h).nullClass =
      P.picardLatticeCarrierEquiv (Additive.ofMul P.boundaryLineBundleClass) :=
  P.squareZeroCycleOfPrimitive_nullClass h _

/-- **Linear independence of boundary components.** On any nef square-zero
`CyclePair`, the classes `[D_0], …, [D_{n-1}]` are `ℤ`-linearly independent in `Pic(Y)`. -/
theorem linearIndependent_boundaryPrime_of_isNefSquareZero (h : P.IsNefSquareZero) :
    LinearIndependent ℤ (fun j : ZMod n ↦
      Additive.ofMul (LineBundleClass.primeDivisorClass (P.boundaryPrime j))) := by
  have hli : LinearIndependent ℤ (fun j : ZMod n ↦ P.picardLatticeCarrierEquiv
      (Additive.ofMul (LineBundleClass.primeDivisorClass (P.boundaryPrime j)))) :=
    (P.squareZeroCycle h).linearIndependent
  have hmap := hli.map' P.picardLatticeCarrierEquiv.symm.toLinearMap
    P.picardLatticeCarrierEquiv.symm.ker
  simpa only [Function.comp_def, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    using hmap

/-- **Length bound for nef square-zero cycle pairs.** A nef square-zero `CyclePair`
has at most `9` boundary components (`1 ≤ n ≤ 9`). -/
theorem le_nine_of_isNefSquareZero (h : P.IsNefSquareZero) : n ≤ 9 := by
  let : P.picardLattice.IsNondegenerate := P.isNondegenerate_picardLattice
  have hle := (P.squareZeroCycle h).add_one_le_finrank
  rw [P.finrank_picardLattice_of_isNefSquareZero h] at hle
  omega

/-- **Unconditional orthogonal rank formula.** For every nef square-zero `CyclePair`
with `n` boundary components over an algebraically closed field (of any characteristic),
`rank D^⊥ = 10 - n`. -/
theorem finrank_boundaryOrthogonal_of_isNefSquareZero (h : P.IsNefSquareZero) :
    Module.finrank ℤ P.boundaryOrthogonal = 10 - n := by
  let : P.picardLattice.IsNondegenerate := P.isNondegenerate_picardLattice
  have hadd := (P.squareZeroCycle h).finrank_cycleOrthogonal_add
  rw [P.finrank_picardLattice_of_isNefSquareZero h] at hadd
  have heq : Module.finrank ℤ P.boundaryOrthogonal =
      Module.finrank ℤ (P.squareZeroCycle h).cycleOrthogonal :=
    (P.boundaryOrthogonalEquivSquareZeroCycle h
      (P.isPrimitive_boundaryLineBundleClass_of_isNefSquareZero h)).finrank_eq
  omega

/-- For a nef square-zero `CyclePair` with `n = 9` components, `D^⊥ = ℤ · [D]`. -/
theorem boundaryOrthogonal_eq_span_boundary_of_isNefSquareZero_of_eq_nine
    (h : P.IsNefSquareZero) (hn : n = 9) :
    P.boundaryOrthogonal = ℤ ∙ Additive.ofMul P.boundaryLineBundleClass := by
  let : P.picardLattice.IsNondegenerate := P.isNondegenerate_picardLattice
  have hrank : n + 1 = Module.finrank ℤ P.picardLattice := by
    rw [P.finrank_picardLattice_of_isNefSquareZero h, hn]
  have hcyc := (P.squareZeroCycle h).cycleOrthogonal_eq_span_nullClass_of_finrank_eq hrank
  ext x
  rw [← P.picardLatticeCarrierEquiv_mem_cycleOrthogonal_iff h
      (P.isPrimitive_boundaryLineBundleClass_of_isNefSquareZero h),
    ← P.squareZeroCycle_def h,
    hcyc, P.squareZeroCycle_nullClass, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact exists_congr fun a ↦ by
    rw [← map_zsmul, P.picardLatticeCarrierEquiv.injective.eq_iff]

/-- The square of the saturation index of the boundary cycle sublattice divides `n`
(Looijenga's divisibility `s² ∣ n`). -/
theorem saturationIndex_sq_dvd_of_isNefSquareZero (h : P.IsNefSquareZero) :
    (P.squareZeroCycle h).saturationIndex ^ 2 ∣ n :=
  (P.squareZeroCycle h).saturationIndex_sq_dvd

/-- For a nef square-zero `CyclePair` with a square-free number of boundary components `n`
(in particular `n ∈ {1, 2, 3, 5, 6, 7}`), the saturation index of the boundary cycle sublattice
is `1`. -/
theorem saturationIndex_eq_one_of_isNefSquareZero_of_squarefree
    (h : P.IsNefSquareZero) (hn : Squarefree n) :
    (P.squareZeroCycle h).saturationIndex = 1 :=
  Nat.isUnit_iff.mp (hn (P.squareZeroCycle h).saturationIndex
    (by simpa only [sq] using P.saturationIndex_sq_dvd_of_isNefSquareZero h))

/-- For a nef square-zero `CyclePair` with `n = 9` components, the saturation index of the boundary
cycle sublattice is `3` (`s² = 9`). -/
theorem saturationIndex_eq_three_of_isNefSquareZero_of_eq_nine
    (h : P.IsNefSquareZero) (hn : n = 9) :
    (P.squareZeroCycle h).saturationIndex = 3 := by
  have hsq : (P.squareZeroCycle h).saturationIndex ^ 2 = 9 :=
    ((P.squareZeroCycle h).saturationIndex_sq_eq_of_finrank_eq
      P.isUnimodular_picardLattice
      (by rw [P.finrank_picardLattice_of_isNefSquareZero h, hn])).trans hn
  nlinarith

/-- The reduced boundary orthogonal lattice `R = D^⊥ / ℤδ` of a nef square-zero `CyclePair`,
packaged as a `TauCeti.IntegralLattice`. -/
abbrev reducedBoundaryOrthogonalLattice (h : P.IsNefSquareZero) :=
  (P.picardLattice.isotropicQuotient (P.squareZeroCycle h).nullClass).restrict
    (P.squareZeroCycle h).isotropicQuotientOrthogonal

/-- **Rank of the reduced orthogonal lattice `R = D^⊥ / ℤδ`.** For every nef
square-zero `CyclePair`, `R` has rank `9 - n`. -/
theorem finrank_reducedBoundaryOrthogonalLattice (h : P.IsNefSquareZero) :
    Module.finrank ℤ (P.reducedBoundaryOrthogonalLattice h) = 9 - n := by
  let : P.picardLattice.IsNondegenerate := P.isNondegenerate_picardLattice
  have hadd := (P.squareZeroCycle h).finrank_isotropicQuotientOrthogonal_add_add_one
  rw [P.finrank_picardLattice_of_isNefSquareZero h] at hadd
  rw [((P.picardLattice.isotropicQuotient (P.squareZeroCycle h).nullClass).restrictCarrierEquiv
    (P.squareZeroCycle h).isotropicQuotientOrthogonal).symm.finrank_eq]
  omega

/-- **Negative definiteness of `R = D^⊥ / ℤδ`.** For every nef square-zero
`CyclePair`, the reduced orthogonal lattice `R = D^⊥ / ℤδ` is negative definite. -/
theorem isNegDef_reducedBoundaryOrthogonalLattice (h : P.IsNefSquareZero) :
    (P.reducedBoundaryOrthogonalLattice h).IsNegDef :=
  letI : P.picardLattice.IsNondegenerate := P.isNondegenerate_picardLattice
  (P.squareZeroCycle h).isNegDef_restrict_isotropicQuotientOrthogonal P.sigPos_picardLattice

/-- **Signature of `R = D^⊥ / ℤδ`.** For every nef square-zero `CyclePair` with `n` boundary
components, the reduced orthogonal lattice has signature `(0, 0, 9 - n)`. -/
theorem signature_reducedBoundaryOrthogonalLattice (h : P.IsNefSquareZero) :
    (P.reducedBoundaryOrthogonalLattice h).signature = (0, 0, 9 - n) := by
  obtain ⟨hpos, hnull⟩ :=
    (P.reducedBoundaryOrthogonalLattice h).isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero.mp
      (P.isNegDef_reducedBoundaryOrthogonalLattice h)
  have hsum := (P.reducedBoundaryOrthogonalLattice h).signature_sum_eq_finrank
  rw [← (P.reducedBoundaryOrthogonalLattice h).finrank_carrier,
    P.finrank_reducedBoundaryOrthogonalLattice h, hpos, hnull, zero_add, zero_add] at hsum
  exact Prod.ext hpos (Prod.ext hnull hsum)

/-- **Evenness of `R = D^⊥ / ℤδ`.** For every nef square-zero `CyclePair`, the
reduced orthogonal lattice `R = D^⊥ / ℤδ` is even. -/
theorem isEven_reducedBoundaryOrthogonalLattice (h : P.IsNefSquareZero) :
    (P.reducedBoundaryOrthogonalLattice h).IsEven := by
  refine (P.squareZeroCycle h).isEven_restrict_isotropicQuotientOrthogonal fun x hxK ↦ ?_
  obtain ⟨z, rfl⟩ := P.picardLatticeCarrierEquiv.surjective x
  rw [P.integralForm_picardLatticeCarrierEquiv]
  exact P.even_self_intersection_of_mem_boundaryOrthogonal
    ((P.picardLatticeCarrierEquiv_mem_cycleOrthogonal_iff h _ z).mp hxK)

end UniverseZero

end QPainleve.CyclePair
