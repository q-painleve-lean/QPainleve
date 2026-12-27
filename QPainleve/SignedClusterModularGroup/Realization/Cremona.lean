/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Chow.Cremona
public import QPainleve.LinearAlgebra.BilinearForm.Conjugation
public import QPainleve.SignedClusterModularGroup.Boundary.Isometry
public import QPainleve.SignedClusterModularGroup.Realization.Boundary
public import QPainleve.SignedClusterModularGroup.Realization.Presentation.Cremona.Comparison

import QPainleve.SignedClusterModularGroup.Boundary.Conjugation
import QPainleve.SignedClusterModularGroup.Boundary.Cremona

/-!
# Cremona isometries in the Picard marking

For a marked nef square-zero anticanonical cycle without internal `(-2)` curves,
the marked Picard action projects onto the Cremona isometry group of the surface.
For at least three boundary components this projection is an equivalence.
For one or two components the rotation group is the Cremona isometry group,
and the signed group has an extra direct factor of order two.

The marked comparisons transport the Cremona projection of the numbered cycle
through the Picard marking. A signed cluster modular group identification
with the marked isometries then gives a Cremona projection and a branch sign.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData LineBundleClass LinearMap
open QPainleve.SignedBoundaryIsometryGroup

universe u

namespace QPainleve.SignedClusterModularGroup.MarkedPair

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} [NeZero n] {L : Type u}
  [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
  (M : MarkedPair k n B)

local notation "D" => M.pair.hom.left.ker
local notation "hD" => M.isEffectiveCartier_boundaryIdeal
local notation "d" => M.boundaryClass hD
local notation "Cr" => Chow.cremonaIsometryGroup k M.surface

variable [IsRationalOver (M.surface ↘ Spec (CommRingCat.of k))]
  (hcan :
    (LineBundleClass.mk M.isEffectiveCartier_boundaryIdeal.toInvertibleSheaf)⁻¹ =
      (LineBundleClass.mk (Scheme.canonicalBundle k M.surface 2))⁻¹)
  (hnef : (LineBundleClass.mk M.isEffectiveCartier_boundaryIdeal.toInvertibleSheaf)⁻¹.IsNef k
    (M.surface ↘ Spec (CommRingCat.of k)))
  (hsq : let a := (LineBundleClass.mk M.isEffectiveCartier_boundaryIdeal.toInvertibleSheaf)⁻¹
    Chow.classIntersectionNumber k M.surface a a = 0)
  (hroot :
    ∀ r : CodimensionOnePoint M.surface,
      Disjoint (closure {(r : M.surface)}) M.pair.hom.left.ker.support →
      Chow.classIntersectionNumber k M.surface (primeDivisorClass r) (primeDivisorClass r) ≠ -2)

local notation "a" =>
  (fun j ↦ Additive.ofMul (primeDivisorClass
    (boundaryPrimeEmbedding D (Scheme.NodalCycleNumbering.boundaryPrimeEquiv M.imageCycle hD j))))

omit [IsRationalOver (M.surface ↘ Spec (.of k))] in
private theorem marking_symm_imageCycle_class :
    ∀ j : ZMod n, M.marking.symm (a j) = d ((1 : ℤˣ) • j + 0) := by
  intro j
  simp only [M.boundaryPrimeEmbedding_imageCycle hD, one_smul, add_zero]
  have hj : M.marking (d j) = Additive.ofMul (primeDivisorClass (M.boundaryPrime hD j)) :=
    (M.picardMarking_apply (d j)).symm.trans (M.picardMarking_boundaryClass hD j)
  exact (congrArg M.marking.symm hj.symm).trans (M.marking.symm_apply_apply _)

local notation "markingCongr" =>
  SignedBoundaryIsometryGroup.congr M.marking.symm M.marking_symm_imageCycle_class

/-- The signed marked Picard isometry acts on the surface by conjugating through the marking.
For a square-zero anticanonical boundary without internal `(-2)` curves the action preserves
the effective classes and the canonical class. -/
def cremonaPicardHom :
    signedBoundaryIsometryGroup B d →* Cr := by
  exact (M.imageCycle.cremonaProjection hD (inv_injective hcan) hnef hsq hroot).comp
    (markingCongr).toMonoidHom

/-- The projection evaluates by conjugating the underlying marked isometry. -/
@[simp]
theorem cremonaPicardHom_apply (g : signedBoundaryIsometryGroup B d) :
    (M.cremonaPicardHom hcan hnef hsq hroot g).val =
      M.marking.isometryGroupCongr (toIsometry B d g) := by
  simp only [cremonaPicardHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  refine (M.imageCycle.val_cremonaProjection_apply hD (inv_injective hcan) hnef hsq hroot
    (markingCongr g)).trans ?_
  simpa only [toIsometry_apply, BilinForm.IsometryEquiv.symm_symm] using
    congrArg Prod.fst (coe_congr M.marking.symm M.marking_symm_imageCycle_class g)

/-- Every Cremona isometry comes from a signed isometry of the marked boundary. -/
theorem cremonaPicardHom_surjective :
    Function.Surjective (M.cremonaPicardHom hcan hnef hsq hroot) := by
  exact (M.imageCycle.cremonaProjection_surjective hD (inv_injective hcan) hnef hsq hroot).comp
    (markingCongr).surjective

/-- For three or more components the Cremona projection determines the signed isometry. -/
def signedBoundaryIsometryEquivCremona (hn : 3 ≤ n) :
    signedBoundaryIsometryGroup B d ≃* Cr := by
  refine MulEquiv.ofBijective (M.cremonaPicardHom hcan hnef hsq hroot) ⟨?_, ?_⟩
  · exact (M.imageCycle.cremonaProjection_injective hD (inv_injective hcan) hnef hsq hroot hn).comp
      (markingCongr).injective
  · exact M.cremonaPicardHom_surjective hcan hnef hsq hroot

/-- The large-boundary equivalence is the Cremona Picard projection. -/
@[simp]
theorem signedBoundaryIsometryEquivCremona_apply (hn : 3 ≤ n)
    (g : signedBoundaryIsometryGroup B d) :
    M.signedBoundaryIsometryEquivCremona hcan hnef hsq hroot hn g =
      M.cremonaPicardHom hcan hnef hsq hroot g :=
  (rfl)

/-- For one or two boundary components, every Cremona isometry is a unique marked rotation. -/
def boundaryRotationEquivCremona (hn : n ≤ 2) :
    boundaryRotationGroup B d ≃* Cr := by
  exact (boundaryRotationGroupCongr M.marking.symm M.marking_symm_imageCycle_class).trans
    (M.imageCycle.boundaryRotationEquivCremona hD (inv_injective hcan) hnef hsq hroot hn)

/-- The rotation equivalence acts by the same marked Picard projection at sign one. -/
@[simp]
theorem boundaryRotationEquivCremona_apply (hn : n ≤ 2) (g : boundaryRotationGroup B d) :
    M.boundaryRotationEquivCremona hcan hnef hsq hroot hn g =
      M.cremonaPicardHom hcan hnef hsq hroot (rotationInclusion B d g) := by
  simp only [boundaryRotationEquivCremona, MulEquiv.trans_apply, cremonaPicardHom,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, congr_rotationInclusion]
  exact M.imageCycle.boundaryRotationEquivCremona_apply hD (inv_injective hcan) hnef hsq hroot hn _

/-- For one or two boundary components the signed group is the direct product of Cremona
isometries and the sign group. -/
def signedBoundaryIsometryEquivCremonaProd (hn : n ≤ 2) :
    signedBoundaryIsometryGroup B d ≃* Cr × ℤˣ := by
  exact (markingCongr).trans
    (M.imageCycle.signedBoundaryIsometryEquivCremonaProd hD (inv_injective hcan) hnef hsq hroot hn)

/-- The two coordinates of the small-boundary equivalence are the Cremona projection and
the original sign. -/
@[simp]
theorem signedBoundaryIsometryEquivCremonaProd_apply (hn : n ≤ 2)
    (g : signedBoundaryIsometryGroup B d) :
    M.signedBoundaryIsometryEquivCremonaProd hcan hnef hsq hroot hn g =
      (M.cremonaPicardHom hcan hnef hsq hroot g, sign B d g) := by
  simp only [signedBoundaryIsometryEquivCremonaProd, MulEquiv.trans_apply, cremonaPicardHom,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  refine (M.imageCycle.signedBoundaryIsometryEquivCremonaProd_apply hD (inv_injective hcan)
    hnef hsq hroot hn (markingCongr g)).trans (Prod.ext rfl ?_)
  simpa only [SignedBoundaryIsometryGroup.sign_apply] using
    congrArg Prod.snd (coe_congr M.marking.symm M.marking_symm_imageCycle_class g)

end QPainleve.SignedClusterModularGroup.MarkedPair

namespace QPainleve.SignedClusterModularGroup.MarkedPair

open MulOpposite QPainleve.Cluster

variable {K : Type u} [Field K] [IsAlgClosed K] {k : Type*} [Field k]
  {n : ℕ} [NeZero n] {L : Type u} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
  {ι : Type*} [DecidableEq ι] {E : SkewExchangeMatrix ι}
  (M : MarkedPair K n B)

local notation "Cr" => Chow.cremonaIsometryGroup K M.surface
local notation "Γs" => (SignedClusterModularGroup k E)ᵐᵒᵖ

variable [IsRationalOver (M.surface ↘ Spec (CommRingCat.of K))]
  (hcan : (LineBundleClass.mk M.isEffectiveCartier_boundaryIdeal.toInvertibleSheaf)⁻¹ =
    (LineBundleClass.mk (Scheme.canonicalBundle K M.surface 2))⁻¹)
  (hnef : (LineBundleClass.mk M.isEffectiveCartier_boundaryIdeal.toInvertibleSheaf)⁻¹.IsNef K
    (M.surface ↘ Spec (CommRingCat.of K)))
  (hsq : let a := (LineBundleClass.mk M.isEffectiveCartier_boundaryIdeal.toInvertibleSheaf)⁻¹
    Chow.classIntersectionNumber K M.surface a a = 0)
  (hroot : ∀ p : CodimensionOnePoint M.surface, Disjoint (closure {(p : M.surface)})
    M.pair.hom.left.ker.support →
    Chow.classIntersectionNumber K M.surface (primeDivisorClass p) (primeDivisorClass p) ≠ -2)
  {d' : ZMod n → L} (hd : M.boundaryClass M.isEffectiveCartier_boundaryIdeal = d')
  (Θ : (SignedClusterModularGroup k E)ᵐᵒᵖ ≃* signedBoundaryIsometryGroup B d')
  (hΘ : ((sign B d').comp Θ.toMonoidHom).ker.unop = (clusterModularGroupInclusion k E).range)

include hd in
/-- The signed Picard identification on a marked surface with no internal `(-2)` curves
gives the projection to Cremona isometries together with the boundary sign. -/
noncomputable def clusterCremonaComparison : ClusterCremonaComparison (k := k) E n Cr := by
  subst d'
  let π := M.cremonaPicardHom hcan hnef hsq hroot
  have hinj (hn : 3 ≤ n) : Function.Injective π := by
    intro x y hxy
    apply (M.signedBoundaryIsometryEquivCremona hcan hnef hsq hroot hn).injective
    simpa only [M.signedBoundaryIsometryEquivCremona_apply] using hxy
  exact ClusterCremonaComparison.ofPicardEquiv Θ hΘ π
    (M.cremonaPicardHom_surjective hcan hnef hsq hroot) hinj
    (M.signedBoundaryIsometryEquivCremonaProd hcan hnef hsq hroot)
    (M.signedBoundaryIsometryEquivCremonaProd_apply hcan hnef hsq hroot)

/-- The Cremona projection is the lattice action of the signed Picard image in the
marking of the chosen surface. -/
@[simp]
theorem val_clusterCremonaComparison_projection_apply (x : Γs) :
    ((M.clusterCremonaComparison hcan hnef hsq hroot hd Θ hΘ).projection x).val =
      M.marking.isometryGroupCongr (toIsometry B d' (Θ x)) := by
  subst d'
  dsimp only [clusterCremonaComparison]
  erw [ClusterCremonaComparison.ofPicardEquiv_projection_apply]
  exact M.cremonaPicardHom_apply hcan hnef hsq hroot (Θ x)

/-- The sign of the Cremona comparison is the sign of the signed Picard image. -/
@[simp]
theorem clusterCremonaComparison_sign_apply (x : Γs) :
    (M.clusterCremonaComparison hcan hnef hsq hroot hd Θ hΘ).sign x =
      (Θ x).val.2 := by
  subst d'
  dsimp only [clusterCremonaComparison]
  erw [ClusterCremonaComparison.ofPicardEquiv_sign_apply,
    SignedBoundaryIsometryGroup.sign_apply]

end QPainleve.SignedClusterModularGroup.MarkedPair
