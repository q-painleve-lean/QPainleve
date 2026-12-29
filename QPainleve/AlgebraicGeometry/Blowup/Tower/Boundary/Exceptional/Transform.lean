/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Boundary
import QPainleve.AlgebraicGeometry.Blowup.Exceptional.FirstKind
import QPainleve.AlgebraicGeometry.Blowup.StrictTransform.Residual
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ClosedPoint

/-! # The class and boundary cut of a regular curve under a point blowup -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry LineBundleClass Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

open QPainleve

variable {D X Y : Scheme.{u}} {i : D ⟶ X} {n : ℕ}

/-- A regular integral Cartier curve of class `A` cutting out `J` on the boundary. -/
@[expose] def HasBoundaryCurve (b : D ⟶ Y) (J : D.IdealSheafData) (A : LineBundleClass Y) : Prop :=
  ∃ (C : Y.IdealSheafData) (hC : C.IsEffectiveCartier),
    IsRegular C.subscheme ∧ IsIntegral C.subscheme ∧ topologicalKrullDim C.subscheme = 1 ∧
    C.comap b = J ∧ (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹ = A

/-- A closed point on the boundary is closed on the surface. -/
theorem WithBoundary.isClosed_boundary_point (T : WithBoundary i n Y)
    {p : D} (hp : IsClosed ({p} : Set D)) :
    IsClosed ({T.boundaryι p} : Set Y) := by
  simpa using T.boundaryι.isClosedEmbedding.isClosedMap _ hp

variable (T : WithBoundary i n Y) {p : D} (hp : IsClosed ({p} : Set D))
    (hpC : (D.fromSpecResidueField p).ker.IsEffectiveCartier)
    (hd : ringKrullDim (Y.presheaf.stalk (T.boundaryι p)) = 2)

include hp hd in
/-- The exceptional divisor represents the new class and meets the boundary at the centre. -/
theorem WithBoundary.hasBoundaryCurve_exceptional
    [IsRegularLocalRing (Y.presheaf.stalk (T.boundaryι p))] :
    let J := (D.fromSpecResidueField p).ker
    let I := J.map T.boundaryι
    HasBoundaryCurve (T.snoc J hpC).boundaryι J I.blowupExceptionalClass := by
  intro J I
  let C := I.comap I.blowupToBase
  have hp' := T.isClosed_boundary_point hp
  have hI := T.boundaryι.map_ker_fromSpecResidueField p
  have hE : C.IsExceptionalCurveOfFirstKind := by
    exact (congrArg (fun K : Y.IdealSheafData ↦
      (K.comap K.blowupToBase).IsExceptionalCurveOfFirstKind) hI).mpr
      (isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint _ hp' hd)
  have hInt := hE.isIntegral_subscheme
  have hDim := hE.topologicalKrullDim_subscheme
  obtain ⟨_, F, _, e, -⟩ := hE
  have : Smooth (projectiveLine F ↘ Spec (.of F)) := SmoothOfRelativeDimension.smooth 1 _
  have : IsRegular (projectiveLine F) := IsRegular.of_smooth (projectiveLine F ↘ Spec (.of F))
  exact ⟨C, I.isEffectiveCartier_comap_blowupToBase, IsRegular.of_isOpenImmersion e.inv,
    hInt, hDim, T.comap_exceptional_boundaryι_snoc J hpC, I.blowupExceptionalClass_def.symm⟩

include hp hd in
/-- Strict transform subtracts the stalk order times the new exceptional class.
The boundary cut loses the same power of the centre ideal. -/
theorem WithBoundary.exists_strictTransform_curve [IsIntegral Y] [IsNoetherian Y]
    [IsRegularLocalRing (Y.presheaf.stalk (T.boundaryι p))]
    {C : Y.IdealSheafData} (hC : C.IsEffectiveCartier)
    [IsRegular C.subscheme] [IsIntegral C.subscheme] (hdim : topologicalKrullDim C.subscheme = 1) :
    let J := (D.fromSpecResidueField p).ker
    let I := J.map T.boundaryι
    let m := (C.stalkOrder (T.boundaryι p)).toNat
    ∃ (C' : I.blowup.IdealSheafData) (hC' : C'.IsEffectiveCartier),
      IsRegular C'.subscheme ∧ IsIntegral C'.subscheme ∧
      topologicalKrullDim C'.subscheme = 1 ∧
      C'.comap (T.snoc J hpC).boundaryι * J ^ m = C.comap T.boundaryι ∧
      (LineBundleClass.mk hC'.toInvertibleSheaf)⁻¹ =
        pullback I.blowupToBase (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹ *
          I.blowupExceptionalClass⁻¹ ^ m := by
  intro J I m
  have hp' := T.isClosed_boundary_point hp
  have hI : I = (Y.fromSpecResidueField (T.boundaryι p)).ker :=
    T.boundaryι.map_ker_fromSpecResidueField p
  have hcart : (I.comap C.subschemeι).IsEffectiveCartier := by
    rw [hI]
    exact C.subschemeι.isEffectiveCartier_comap_ker_fromSpecResidueField hdim hp'
  let j := I.blowupLift C.subschemeι hcart
  have : IsClosedImmersion j := I.isClosedImmersion_blowupLift _ _
  have hker : j.ker = (I.blowupMap C.subschemeι).ker := by
    rw [ker_blowupLift, ker_blowupMap]
  have hs : ∃ hS : j.ker.IsEffectiveCartier,
      (LineBundleClass.mk hS.toInvertibleSheaf)⁻¹ =
        pullback I.blowupToBase (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹ *
          I.blowupExceptionalClass⁻¹ ^ m := by
    rw [hker, hI, Y.ker_fromSpecResidueField_eq_vanishingIdeal]
    exact ⟨hC.strictTransform_pointBlowup hp' hd,
      hC.toLineBundleClass_strictTransform_pointBlowup hp' hd⟩
  obtain ⟨hC', hclass⟩ := hs
  refine ⟨j.ker, hC', IsRegular.of_isOpenImmersion (inv j.toImage),
    IsIntegral.of_isIso j.toImage,
    j.toImage.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm.trans hdim, ?_, hclass⟩
  have he := (hC.comap_blowupToBase_eq_pow_mul_ker_blowupMap_of_isClosed hp').trans (mul_comm _ _)
  rw [← Y.ker_fromSpecResidueField_eq_vanishingIdeal, ← hI] at he
  rw [← hker] at he
  have hre := congrArg (fun F ↦ F.comap (T.snoc J hpC).boundaryι) he.symm
  simp only [comap_mul, comap_pow] at hre
  rw [T.comap_exceptional_boundaryι_snoc J hpC, ← comap_comp,
    T.boundaryι_snoc_blowupToBase] at hre
  exact hre

end TauCeti.AlgebraicGeometry.BlowupTower
