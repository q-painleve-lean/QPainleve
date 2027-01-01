/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.ExchangeMatrix
public import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.Period.Noncollision
public import QPainleve.SignedClusterModularGroup.Realization.Presentation.Cremona.NodalModel
public import QPainleve.SignedClusterModularGroup.Realization.Presentation.NodalPicardGroupIdentification

import QPainleve.SignedClusterModularGroup.Realization.Anticanonical
import QPainleve.SignedClusterModularGroup.Realization.NodalFiber
import QPainleve.SignedClusterModularGroup.Realization.Presentation.Group
import QPainleve.SignedClusterModularGroup.Realization.Surjectivity.Periods
import QPainleve.AlgebraicGeometry.LogCalabiYau.Numerics

/-!
# Cremona comparison on a root-free fiber

A reference surface of a marked toric presentation can have internal roots.
In the same marked family, period avoidance supplies a fiber without internal
roots whose center belongs to every word's noncollision open. The Cremona
projection on this fiber uses the family's signed Picard identification. Its
values are Picard pullback in the marking of the selected fiber, and its sign is
the inversion parity of a loop.

The center selection uses the compatible-period theorem with the identity
boundary isometry.
-/

public section

open AlgebraicGeometry CategoryTheory MulOpposite Quiver
open QPainleve.CharacterTorus QPainleve.Cluster QPainleve.SignedBoundaryIsometryGroup
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Toric
open Scheme Scheme.IdealSheafData

namespace QPainleve.SignedClusterModularGroup.CompleteToricPresentation

variable {k₀ : Type} [Field k₀] [IsAlgClosed k₀] [Uncountable k₀] [NeZero (2 : k₀)]

open GeometricRealization

local notation "S" => Spec (CommRingCat.of k₀)
local notation "Centers[" r "]" => Over.mk (structureMap k₀ (Fin r → ℤ))
local notation "XTor[" r "]" => scheme k₀ (Fin r →₀ ℤ)

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {b : Module.Basis (Fin 2) ℤ N} {r n : ℕ} [NeZero n]
  {L γ : Type} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
  {Q : CompleteToricPresentation k₀ i b r L γ} {E : SkewExchangeMatrix (Fin r)}

omit [NeZero (2 : k₀)] in
/-- In a marked toric family with one primitive nef square-zero reference fiber,
there is a fiber without any prime curve disjoint from its boundary. Its center
lies in the noncollision open of every word starting at the seed. The same
signed Picard identification gives the Cremona projection on that fiber and
computes its branch sign. -/
theorem NodalPicardGroupIdentification.exists_root_free_cremonaComparison
    {k : Type*} [Field k] {d : ZMod n → L}
    (G : NodalPicardGroupIdentification (B := B) Q k E d) {c : Point Centers[r]}
    (hE : E.matrix = chargeExchangeMatrix b.detDualEquiv.toLinearMap (Fan.rayChargeMap Q.rays))
    (hprim : IsPrimitive (Additive.ofMul (G.family c).boundaryLineBundleClass))
    (hnef : (G.family c).boundaryLineBundleClass.IsNef k₀ ((G.family c).surface ↘ S))
    (hsq : Chow.classIntersectionNumber k₀ (G.family c).surface
      (G.family c).boundaryLineBundleClass (G.family c).boundaryLineBundleClass = 0) :
    ∃ a : Point Centers[r],
      let M := G.family a
      (∀ ⦃F : SkewExchangeMatrix (Fin r)⦄ (w : Word E F),
        a.left (default : S) ∈ w.centerOpen k₀ (Fan.rayChargeSeed b Q.rays hE)) ∧
      (∀ p : CodimensionOnePoint M.surface,
        ¬Disjoint (closure {(p : M.surface)}) (M.boundaryIdeal.support : Set M.surface)) ∧
      IsPrimitive (Additive.ofMul M.boundaryLineBundleClass) ∧
      M.boundaryLineBundleClass.IsNef k₀ (M.surface ↘ S) ∧
      Chow.classIntersectionNumber k₀ M.surface
        M.boundaryLineBundleClass M.boundaryLineBundleClass = 0 ∧
      ∃ P : ClusterCremonaComparison (k := k) E n (Chow.cremonaIsometryGroup k₀ M.surface),
        ∀ x : (SignedClusterModularGroup k E)ᵐᵒᵖ,
          (P.projection x).val = M.marking.isometryGroupCongr (toIsometry B d (G.signedEquiv x)) ∧
          P.sign x = (G.signedEquiv x).val.2 := by
  have hmark (z : Point Centers[r]) : (G.family z).boundaryClass = d :=
    funext (G.boundaryClass_eq z)
  let P := Fan.rayChargeSeed b Q.rays hE
  have hcharge : P.charge.ker ≤ (Fan.rayChargeMap Q.rays).ker := by
    rw [Fan.rayChargeSeed_charge]
  obtain ⟨a, _, ha, _, hopen, hroot, _, _⟩ :=
    Q.exists_root_free_fibers_with_compatible_periods P hcharge hmark
      (1 : signedBoundaryIsometryGroup B d) (fun z _ ↦ G.hasNodalModel z)
  let M := G.family a
  let : IsRationalOver (M.surface ↘ S) := ha.isRationalOver
  obtain ⟨hprim', hnef', hsq'⟩ :=
    ((G.family c).primitive_nef_square_zero_iff_of_boundaryClass_eq
      M.toMarkedPair
      (congrFun ((hmark c).trans (hmark a).symm))).mp
      ⟨hprim, hnef, hsq⟩
  let C := M.clusterCremonaComparison (congrArg Inv.inv (ha.canonicalClass))
    hnef' hsq' (fun p hp ↦ (hroot p hp).elim) (hmark a)
    G.signedEquiv G.sign_ker_unop
  refine ⟨a, fun _ w ↦ (hopen w).1, hroot, hprim', hnef', hsq', C, fun x ↦ ⟨?_, ?_⟩⟩
  · simp only [C, M, MarkedPair.val_clusterCremonaComparison_projection_apply]
  · simp only [C, MarkedPair.clusterCremonaComparison_sign_apply]

/-- One primitive nef square-zero nodal model yields a Cremona comparison on a
root-free fiber of its marked toric family, while retaining the given reference
model. The projection and sign use the family's geometric Picard identification. -/
theorem exists_cluster_cremona_comparison_of_root_free_fiber
    {c : Point Centers[r]} {M₀ : MarkedSurface k₀ n B XTor[r]}
    (href : Q.HasNodalModel c M₀)
    (hE : E.matrix = chargeExchangeMatrix b.detDualEquiv.toLinearMap (Fan.rayChargeMap Q.rays))
    (hprim : IsPrimitive (Additive.ofMul M₀.boundaryLineBundleClass))
    (hnef : M₀.boundaryLineBundleClass.IsNef k₀ (M₀.surface ↘ S))
    (hsq : Chow.classIntersectionNumber k₀ M₀.surface
      M₀.boundaryLineBundleClass M₀.boundaryLineBundleClass = 0) :
    ∃ G : NodalPicardGroupIdentification (B := B) Q k₀ E
        (M₀.boundaryClass),
      G.family c = M₀ ∧
      ∃ a : Point Centers[r],
        let M := G.family a
        (∀ ⦃F : SkewExchangeMatrix (Fin r)⦄ (w : Word E F),
          a.left (default : S) ∈ w.centerOpen k₀ (Fan.rayChargeSeed b Q.rays hE)) ∧
        (∀ p : CodimensionOnePoint M.surface,
          ¬Disjoint (closure {(p : M.surface)}) (M.boundaryIdeal.support : Set M.surface)) ∧
        IsPrimitive (Additive.ofMul M.boundaryLineBundleClass) ∧
      M.boundaryLineBundleClass.IsNef k₀ (M.surface ↘ S) ∧
        Chow.classIntersectionNumber k₀ M.surface
        M.boundaryLineBundleClass M.boundaryLineBundleClass = 0 ∧
        ∃ P : ClusterCremonaComparison (k := k₀) E n (Chow.cremonaIsometryGroup k₀ M.surface),
          ∀ x : (SignedClusterModularGroup k₀ E)ᵐᵒᵖ,
            (P.projection x).val = M.marking.isometryGroupCongr
              (toIsometry B _ (G.signedEquiv x)) ∧ P.sign x = (G.signedEquiv x).val.2 := by
  obtain ⟨G, hG⟩ := Q.exists_picardGroupEquivs_of_nodal_model href hE hprim hnef hsq
  exact ⟨G, hG, G.exists_root_free_cremonaComparison hE
    (hG.symm ▸ hprim) (hG.symm ▸ hnef) (hG.symm ▸ hsq)⟩

end QPainleve.SignedClusterModularGroup.CompleteToricPresentation
