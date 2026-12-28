/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.SignedClusterModularGroup.Boundary.Cremona
public import QPainleve.SignedClusterModularGroup.Realization.Presentation.Cremona.Comparison

/-!
# Cremona comparison for a signed cluster modular group

The marked comparisons transport the Cremona projection of the numbered cycle
through the Picard marking. A signed cluster modular group identification
with the marked isometries then gives a Cremona projection and a branch sign.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData LineBundleClass LinearMap
open QPainleve.SignedBoundaryIsometryGroup

universe u

namespace QPainleve.MarkedPair

open MulOpposite QPainleve.Cluster QPainleve.SignedClusterModularGroup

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
    M.boundaryIdeal.support →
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

end QPainleve.MarkedPair
