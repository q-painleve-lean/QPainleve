/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Cluster.Word.Center
public import QPainleve.Algebra.Cluster.Word.RationalMap
public import QPainleve.SignedClusterModularGroup.Realization.Presentation

import QPainleve.Algebra.Cluster.Word.Monomial
import QPainleve.Geometry.Toric.Fan.Subdivision.Projective
import QPainleve.SignedClusterModularGroup.Realization.ChargeKernel.Transport
import QPainleve.SignedClusterModularGroup.Realization.NodalFiber
import QPainleve.SignedClusterModularGroup.Realization.Orthogonal
import QPainleve.SignedClusterModularGroup.Realization.Presentation.Boundary

/-!
# Casimir coordinates for change of seed

In two marked toric presentations, the exchange-kernel transport of a connecting
word is the marked Picard pullback on boundary orthogonals multiplied by the
branch sign. The coordinates at either end are the negatives of the total
exceptional coefficients. This makes the connecting Picard action available in
the same integral bases used to compare relations between signed loops.

The comparison uses `GeometricRealization.exponentEquiv_eq_signed_picard_pullback`
for charge coordinates and Mathlib's `LinearMap.toMatrix` for both markings.
-/

public section

open AlgebraicGeometry CategoryTheory Module Quiver
open Scheme TauCeti TauCeti.AlgebraicGeometry TauCeti.Toric
open QPainleve.CharacterTorus QPainleve.Cluster

namespace QPainleve.SignedClusterModularGroup

variable {k₀ : Type} [Field k₀] [IsAlgClosed k₀]

local notation "S" => Spec (CommRingCat.of k₀)
local notation "Centers[" r "]" => Over.mk (structureMap k₀ (Fin r → ℤ))
local notation "XTor[" r "]" => scheme k₀ (Fin r →₀ ℤ)
local notation "Orth[" H "," d "]" =>
  LinearMap.BilinForm.orthogonal H (Submodule.span ℤ (Set.range d))
local notation "K[" E "]" => LinearMap.ker (Matrix.mulVecLin (SkewExchangeMatrix.matrix E))

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {b : Basis (Fin 2) ℤ N} {L γ : Type} [AddCommGroup L]
  {r n : ℕ} [NeZero n]

local instance instNonemptyCasimirCones (Q : CompleteToricPresentation k₀ i b r L γ) :
    Nonempty Q.fan.cones := Q.complete.nonempty_cones

local instance instNeZeroCasimirBoundaryLength (Q : CompleteToricPresentation k₀ i b r L γ) :
    NeZero Q.length := Q.neZero

local instance instPrestableCasimirToricBoundary (Q : CompleteToricPresentation k₀ i b r L γ) :
    PrestableFamily ((Q.fan.toricBoundaryIdeal k₀ Q.complete.nonempty_cones).subscheme ↘ S) :=
  Q.prestable

local instance (Q : CompleteToricPresentation k₀ i b r L γ) :
    (Q.fan.finiteFanScheme k₀).IsProjectiveOver k₀ :=
  Q.fan.isProjectiveOver_finiteFanScheme_of_isComplete k₀ Q.regular Q.complete b

local instance (Q : CompleteToricPresentation k₀ i b r L γ) :
    SmoothOfRelativeDimension 2 ((Q.fan.finiteFanScheme k₀) ↘ S) :=
  Q.smoothOfRelativeDimension_fan

local instance (Q : CompleteToricPresentation k₀ i b r L γ) :
    (LinearMap.BilinForm.prod (Chow.intersectionBilinForm k₀ (Q.fan.finiteFanScheme k₀))
      (-(dotProductBilin ℤ ℤ : LinearMap.BilinForm ℤ (Fin r → ℤ)))).IsPerfPair :=
  Q.isPerfPair_auxiliaryPicardForm

namespace GeometricRealization

variable {N₀ N₁ V₀ V₁ : Type} [AddCommGroup N₀] [AddCommGroup N₁]
  [AddCommGroup V₀] [AddCommGroup V₁] [Module ℝ V₀] [Module ℝ V₁]
  {i₀ : N₀ →+ V₀} {i₁ : N₁ →+ V₁} {b₀ : Basis (Fin 2) ℤ N₀} {b₁ : Basis (Fin 2) ℤ N₁}
  {L₀ L₁ γ₀ γ₁ : Type} [AddCommGroup L₀] [AddCommGroup L₁]
  {B₀ : LinearMap.BilinForm ℤ L₀} {B₁ : LinearMap.BilinForm ℤ L₁}
  {E₀ E₁ : SkewExchangeMatrix (Fin r)} {w : Word E₀ E₁}
  {M₀ : Point (Over.mk (QPainleve.CharacterTorus.structureMap k₀ (Fin r → ℤ))) →
    MarkedSurface k₀ n B₀ (QPainleve.CharacterTorus.scheme k₀ (Fin r →₀ ℤ))}
  {M₁ : Point (Over.mk (QPainleve.CharacterTorus.structureMap k₀ (Fin r → ℤ))) →
    MarkedSurface k₀ n B₁ (QPainleve.CharacterTorus.scheme k₀ (Fin r →₀ ℤ))}
  {C : (Over.mk (QPainleve.CharacterTorus.structureMap k₀ (Fin r → ℤ))).left.PartialMap (Over.mk
    (QPainleve.CharacterTorus.structureMap k₀ (Fin r → ℤ))).left}
  [IsDominant C.hom] [C.IsOver (Over.mk (QPainleve.CharacterTorus.structureMap k₀ (Fin r →
    ℤ))).hom (Over.mk (QPainleve.CharacterTorus.structureMap k₀ (Fin r → ℤ))).hom]
  (R : GeometricRealization (T₀ := (Over.mk (QPainleve.CharacterTorus.structureMap k₀ (Fin r →
    ℤ)))) (T₁ := (Over.mk (QPainleve.CharacterTorus.structureMap k₀ (Fin r → ℤ)))) M₀ M₁ C
      (w.xRationalMap k₀))
  {d₀ : ZMod n → L₀} {d₁ : ZMod n → L₁}
  (hmark₀ : ∀ c j, (M₀ c).boundaryClass (M₀ c).isEffectiveCartier_boundaryIdeal j = d₀ j)
  (hmark₁ : ∀ c j, (M₁ c).boundaryClass (M₁ c).isEffectiveCartier_boundaryIdeal j = d₁ j)

variable (Q₀ : CompleteToricPresentation k₀ i₀ b₀ r L₀ γ₀)
  (Q₁ : CompleteToricPresentation k₀ i₁ b₁ r L₁ γ₁)
  (models₀ : ∀ p : CenterPoint (U := (Over.mk (QPainleve.CharacterTorus.structureMap k₀ (Fin r →
    ℤ)))) (V := (Over.mk (QPainleve.CharacterTorus.structureMap k₀ (Fin r → ℤ)))) C,
    let c := p ≫ PartialMap.domainSource (X := (Over.mk (QPainleve.CharacterTorus.structureMap k₀
      (Fin r → ℤ)))) (Y := (Over.mk (QPainleve.CharacterTorus.structureMap k₀ (Fin r → ℤ)))) C
    Q₀.HasNodalModel c (M₀ c))
  (models₁ : ∀ p : CenterPoint (U := (Over.mk (QPainleve.CharacterTorus.structureMap k₀ (Fin r →
    ℤ)))) (V := (Over.mk (QPainleve.CharacterTorus.structureMap k₀ (Fin r → ℤ)))) C,
    let c := p ≫ PartialMap.domainTarget (X := (Over.mk (QPainleve.CharacterTorus.structureMap k₀
      (Fin r → ℤ)))) (Y := (Over.mk (QPainleve.CharacterTorus.structureMap k₀ (Fin r → ℤ)))) C
    Q₁.HasNodalModel c (M₁ c))
  (hC : C.hom = C.domain.ι ≫ (w.centerIso k₀).hom)

include models₀ models₁ hC

/-- In the unique exchange-kernel coordinates of the endpoint markings, the pullback of
a realized word is its Picard pullback times its branch sign. Both endpoint fans and
the integral coordinates of their Picard lattices can vary independently. -/
theorem exchangeKernelEquiv_toLinearMap_eq_smul_picard_pullback
    (e₀ : Orth[B₀,d₀] ≃ₗ[ℤ] K[E₀]) (e₁ : Orth[B₁,d₁] ≃ₗ[ℤ] K[E₁])
    (he₀ : ∀ x, (Q₀.inclusion x.val).2 = -(e₀ x : Fin r → ℤ))
    (he₁ : ∀ x, (Q₁.inclusion x.val).2 = -(e₁ x : Fin r → ℤ)) :
    w.exchangeKernelEquiv.toLinearMap =
      (R.orientation : ℤ) •
        ((e₁.symm.trans (R.boundaryOrthogonalEquiv hmark₀ hmark₁)).trans e₀).toLinearMap := by
  obtain ⟨p⟩ := nonempty_centerPoint C
  let f₀ := (models₀ p).chargeKernelEquiv (M₀ _).isEffectiveCartier_boundaryIdeal
    (funext (hmark₀ _))
  let f₁ := (models₁ p).chargeKernelEquiv (M₁ _).isEffectiveCartier_boundaryIdeal
    (funext (hmark₁ _))
  have hf₀ := (models₀ p).chargeKernelEquiv_symm_apply (M₀ _).isEffectiveCartier_boundaryIdeal
    (funext (hmark₀ _))
  have hf₁ := (models₁ p).chargeKernelEquiv_symm_apply (M₁ _).isEffectiveCartier_boundaryIdeal
    (funext (hmark₁ _))
  have h₀ (x : Orth[B₀,d₀]) : (f₀ x : Fin r → ℤ) = e₀ x := by simp [f₀, he₀ x]
  have h₁ (x : Orth[B₁,d₁]) : (f₁ x : Fin r → ℤ) = e₁ x := by simp [f₁, he₁ x]
  have htransport (x : Orth[B₁,d₁]) :=
    R.exponentEquiv_eq_signed_picard_pullback hmark₀ hmark₁ f₀ f₁ hf₀ hf₁ hC
      Q₀.rayOrder (fun j ↦ (Q₀.cycle.component_apply j).symm.trans (Q₀.component_eq j))
      (fun j ↦ (Q₀.positive j).1) Q₀.exists_cone_of_numbered_node
      Q₁.rayOrder (fun j ↦ (Q₁.cycle.component_apply j).symm.trans (Q₁.component_eq j))
      (fun j ↦ (Q₁.positive j).1) Q₁.exists_cone_of_numbered_node
      (fun q ↦ by
        obtain ⟨P, hP⟩ :=
          (models₀ q).exists_isNodalContraction (M₀ _).isEffectiveCartier_boundaryIdeal
        exact ⟨⟨P⟩, hP.genus_zero⟩)
      (fun q ↦ by
        obtain ⟨P, hP⟩ :=
          (models₁ q).exists_isNodalContraction (M₁ _).isEffectiveCartier_boundaryIdeal
        exact ⟨⟨P⟩, hP.genus_zero⟩) x
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simpa only [h₀, h₁, LinearEquiv.apply_symm_apply, Path.coe_exchangeKernelEquiv_apply,
    LinearEquiv.trans_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply, Units.smul_def,
    Submodule.coe_smul, map_zsmul] using htransport (e₁.symm x)

variable {κ₀ κ₁ : Type*}
  (β₀ : Basis κ₀ ℤ K[E₀]) (β₁ : Basis κ₁ ℤ K[E₁])

/-- The connecting word's integral transport matrix is the branch sign times the matrix of the
marked Picard pullback, in the boundary-orthogonal bases corresponding to the chosen exchange
kernel bases. The bases at the two ends may have different index types. -/
theorem toMatrix_exchangeKernelEquiv_eq_smul_picard [Finite κ₀] [Fintype κ₁] [DecidableEq κ₁]
    (e₀ : Orth[B₀,d₀] ≃ₗ[ℤ] K[E₀]) (e₁ : Orth[B₁,d₁] ≃ₗ[ℤ] K[E₁])
    (he₀ : ∀ x, (Q₀.inclusion x.val).2 = -(e₀ x : Fin r → ℤ))
    (he₁ : ∀ x, (Q₁.inclusion x.val).2 = -(e₁ x : Fin r → ℤ)) :
    LinearMap.toMatrix β₁ β₀ w.exchangeKernelEquiv.toLinearMap =
      (R.orientation : ℤ) • LinearMap.toMatrix (β₁.map e₁.symm) (β₀.map e₀.symm)
        (R.boundaryOrthogonalEquiv hmark₀ hmark₁).toLinearMap := by
  rw [R.exchangeKernelEquiv_toLinearMap_eq_smul_picard_pullback hmark₀ hmark₁
    Q₀ Q₁ models₀ models₁ hC e₀ e₁ he₀ he₁, map_zsmul,
    LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right]
  rfl

/-- The exchange-kernel matrix of the conjugated loop is obtained by conjugating with the
ordinary Picard pullback matrix. The two branch factors cancel, also for an odd connecting
word. The inverse matrix is computed from the inverse Picard pullback in the reverse bases. -/
theorem toMatrix_exchangeKernelEquiv_reverse_comp_comp_of_picard
    [Fintype κ₀] [Fintype κ₁] [DecidableEq κ₀] [DecidableEq κ₁]
    (e₀ : Orth[B₀,d₀] ≃ₗ[ℤ] K[E₀]) (e₁ : Orth[B₁,d₁] ≃ₗ[ℤ] K[E₁])
    (he₀ : ∀ x, (Q₀.inclusion x.val).2 = -(e₀ x : Fin r → ℤ))
    (he₁ : ∀ x, (Q₁.inclusion x.val).2 = -(e₁ x : Fin r → ℤ))
    (v : Word E₀ E₀) :
    let P := R.boundaryOrthogonalEquiv hmark₀ hmark₁
    LinearMap.toMatrix β₁ β₁ ((w.reverse.comp v).comp w).exchangeKernelEquiv.toLinearMap =
      LinearMap.toMatrix (β₀.map e₀.symm) (β₁.map e₁.symm) P.symm.toLinearMap *
        LinearMap.toMatrix β₀ β₀ v.exchangeKernelEquiv.toLinearMap *
        LinearMap.toMatrix (β₁.map e₁.symm) (β₀.map e₀.symm) P.toLinearMap := by
  dsimp only
  let e := (e₁.symm.trans (R.boundaryOrthogonalEquiv hmark₀ hmark₁)).trans e₀
  let η := R.orientation
  have hw (x : K[E₁]) : w.exchangeKernelEquiv x = η • e x :=
    LinearMap.congr_fun (R.exchangeKernelEquiv_toLinearMap_eq_smul_picard_pullback hmark₀ hmark₁
      Q₀ Q₁ models₀ models₁ hC e₀ e₁ he₀ he₁) x
  have hinv (x : K[E₀]) : w.exchangeKernelEquiv.symm x = e.symm (η⁻¹ • x) := by
    apply w.exchangeKernelEquiv.injective
    rw [LinearEquiv.apply_symm_apply, hw, LinearEquiv.apply_symm_apply, smul_inv_smul]
  have hcomp : ((w.reverse.comp v).comp w).exchangeKernelEquiv.toLinearMap =
      (e.symm.toLinearMap.comp v.exchangeKernelEquiv.toLinearMap).comp e.toLinearMap := by
    apply LinearMap.ext
    intro x
    simp only [Path.exchangeKernelEquiv_comp, Path.exchangeKernelEquiv_reverse,
      LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, hw, hinv, LinearMap.comp_apply,
      LinearMapClass.map_smul_of_tower, smul_inv_smul]
  rw [hcomp, LinearMap.toMatrix_comp β₁ β₀ β₁, LinearMap.toMatrix_comp β₀ β₀ β₁]
  simp only [LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right, LinearEquiv.symm_symm]
  rfl

end GeometricRealization

end QPainleve.SignedClusterModularGroup
