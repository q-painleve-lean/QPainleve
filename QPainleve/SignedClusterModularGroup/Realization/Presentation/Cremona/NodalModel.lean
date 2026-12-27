/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.SignedClusterModularGroup.Realization.Cremona
public import QPainleve.SignedClusterModularGroup.Realization.Endpoint.PicardAction

import QPainleve.SignedClusterModularGroup.Realization.Anticanonical
import QPainleve.SignedClusterModularGroup.Realization.NodalFiber
import QPainleve.SignedClusterModularGroup.Realization.Presentation.Group

/-!
# Cluster modular groups and Cremona isometries

For a marked toric presentation of a primitive nef square-zero anticanonical
cycle without internal `(-2)` curves, Picard pullback maps the opposite signed
cluster modular group onto the Cremona isometry group. The projection is an
equivalence for at least three boundary components. With one or two components,
the signed equivalence also records the branch sign, and the unsigned group
maps isomorphically to the Cremona isometries.

The comparison combines `CompleteToricPresentation.exists_picardGroupEquivs_of_nodal_model`
with `MarkedPair.cremonaPicardHom` to produce a `ClusterCremonaComparison`.
-/

public section

open AlgebraicGeometry CategoryTheory MulOpposite Quiver
open QPainleve.CharacterTorus QPainleve.Cluster QPainleve.SignedBoundaryIsometryGroup
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Toric
open Scheme Scheme.IdealSheafData LineBundleClass

namespace QPainleve.SignedClusterModularGroup.CompleteToricPresentation

variable {k₀ : Type} [Field k₀] [IsAlgClosed k₀] [Uncountable k₀] [NeZero (2 : k₀)]

open GeometricRealization

local notation "S" => Spec (CommRingCat.of k₀)
local notation "Centers[" r "]" => Over.mk (structureMap k₀ (Fin r → ℤ))
local notation "XTor[" r "]" => scheme k₀ (Fin r →₀ ℤ)
local notation "classOf(" h ")" => (LineBundleClass.mk (IsEffectiveCartier.toInvertibleSheaf h))⁻¹
local notation "χ[" c "]" => pointsEquiv k₀ _ (Subtype.mk (Over.Hom.left c) (Over.w c))

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {b : Module.Basis (Fin 2) ℤ N} {r n : ℕ} [NeZero n]
  {L γ : Type} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
  {E : SkewExchangeMatrix (Fin r)}
  (Q : CompleteToricPresentation k₀ i b r L γ)
  {c : Point (Over.mk (QPainleve.CharacterTorus.structureMap k₀ (Fin r →
    ℤ)))} {M₀ : MarkedSurface k₀ n B (QPainleve.CharacterTorus.scheme k₀ (Fin r →₀ ℤ))}

local instance instNonemptyCremonaCones : Nonempty Q.fan.cones := Q.complete.nonempty_cones
local instance instNeZeroCremonaBoundaryLength : NeZero Q.length := Q.neZero
local instance instPrestableCremonaBoundary :
    PrestableFamily ((Q.fan.boundaryIdealSheaf k₀).subscheme ↘ S) :=
      Q.prestable

local notation "Models[" M "," C "]" =>
  HasToricTargetModels (T₀ := Centers[r]) (T₁ := Centers[r]) (b := b) (s := Q.rays)
    (hΦ := Q.regular) (T := Q.cycle) (origin := Q.origin) (ι := Q.inclusion) (P₁ := M)
    (fun z : Point Centers[r] ↦ χ[z]) C

local notation "Cr" => Chow.cremonaIsometryGroup k₀ M₀.surface
local notation "d" => M₀.boundaryClass M₀.isEffectiveCartier_boundaryIdeal

/-- Picard pullback identifies the Cremona isometries of a marked reference fiber
without internal `(-2)` curves as a quotient of the opposite signed cluster modular
group. With at least three boundary components this projection is an equivalence.
With one or two components the projection and the branch sign give a product
equivalence, restricting to the Cremona equivalence on the unsigned subgroup. -/
theorem exists_cluster_cremona_equivs_of_nodal_model
    (href : Q.HasNodalModel c M₀)
    (hE : E.matrix = chargeExchangeMatrix b.detDualEquiv.toLinearMap (Fan.rayChargeMap Q.rays))
    (hprim : IsPrimitive (Additive.ofMul classOf(M₀.isEffectiveCartier_boundaryIdeal)))
    (hnef : (classOf(M₀.isEffectiveCartier_boundaryIdeal)).IsNef k₀ (M₀.surface ↘ S))
    (hsq : Chow.classIntersectionNumber k₀ M₀.surface classOf(M₀.isEffectiveCartier_boundaryIdeal)
      classOf(M₀.isEffectiveCartier_boundaryIdeal) = 0)
    (hroot : letI : SmoothOfRelativeDimension 2 (M₀.surface ↘ S) := M₀.smooth
      ∀ x : CodimensionOnePoint M₀.surface,
        Disjoint (closure {(x : M₀.surface)}) M₀.boundaryIdeal.support →
        let p := primeDivisorClass x
        Chow.classIntersectionNumber k₀ M₀.surface p p ≠ -2) :
    ∃ (M : Point Centers[r] → MarkedSurface k₀ n B XTor[r])
      (hmark : ∀ z j, (M z).boundaryClass (M z).isEffectiveCartier_boundaryIdeal j = d j)
      (P : ClusterCremonaComparison (k := k₀) E n Cr),
      M c = M₀ ∧ (∀ z, Q.HasNodalModel z (M z)) ∧
      ∀ (w : Word E E),
        let x := op (signedClusterModularGroupMap k₀ E (End.of w))
        P.sign x = (-1 : ℤˣ) ^ w.inversionCount ∧
        ∀ {C : Centers[r].left.PartialMap Centers[r].left} [IsDominant C.hom]
          [C.IsOver Centers[r].hom Centers[r].hom]
          (R : GeometricRealization M M C (w.xRationalMap k₀)), Models[M,C] →
          (P.projection x).val = M₀.marking.isometryGroupCongr
            (toIsometry B d (R.toSignedBoundaryIsometry d
              (fun z ↦ (M z).isEffectiveCartier_boundaryIdeal) hmark)) := by
  obtain ⟨G, hGc⟩ :=
    Q.exists_picardGroupEquivs_of_nodal_model href hE hprim hnef hsq
  let : IsRationalOver (M₀.surface ↘ S) := href.isRationalOver
  have hcan := congrArg Inv.inv (href.canonicalClass M₀.isEffectiveCartier_boundaryIdeal)
  let P :=
    M₀.clusterCremonaComparison hcan hnef hsq hroot rfl G.signedEquiv G.sign_ker_unop
  refine ⟨G.family, G.boundaryClass_eq, P, hGc, G.hasNodalModel, fun w ↦ ⟨?_, fun R hR ↦ ?_⟩⟩
  · simpa only [P, MarkedPair.clusterCremonaComparison_sign_apply] using
      G.sign_signedEquiv_apply_word w
  · simp only [P, MarkedPair.val_clusterCremonaComparison_projection_apply,
      G.signedEquiv_apply_word w R hR]

end QPainleve.SignedClusterModularGroup.CompleteToricPresentation
