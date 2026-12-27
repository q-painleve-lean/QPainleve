/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.Node.Period.Restriction
public import QPainleve.Geometry.Toric.Fan.Presentation.Genus
public import QPainleve.SignedClusterModularGroup.Boundary.Isometry
public import QPainleve.SignedClusterModularGroup.Realization.Surface.Classes

import QPainleve.AlgebraicGeometry.Chow.NegativeCurve
import QPainleve.Geometry.Toric.Fan.Picard.Period.Torelli
import QPainleve.Geometry.Toric.Fan.Presentation.Canonical
import QPainleve.SignedClusterModularGroup.Realization.NodalFiber
import QPainleve.SignedClusterModularGroup.Realization.Presentation.Reference
import QPainleve.SignedClusterModularGroup.Realization.Surface.Numerics
import QPainleve.SignedClusterModularGroup.Realization.Surface.Torelli

/-!
# Signed Torelli for marked surface pairs

For root-free marked pairs a signed isometry respecting the periods lifts to
an isomorphism with the prescribed Picard pullback and branch action. Only
the source needs a toric presentation. The proof uses the root-free form
of [Gross, Hacking and Keel's Torelli theorem][GHK].

[GHK]: https://arxiv.org/html/1211.6367v5#S2
-/

public section

open AlgebraicGeometry CategoryTheory DihedralGroup MulOpposite Multiplicative
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Toric
open Scheme Scheme.IdealSheafData LineBundleClass

namespace QPainleve.SignedClusterModularGroup

open SurfacePair (surfaceIso boundaryIso)
open SignedBoundaryIsometryGroup

variable {k₀ : Type} [Field k₀] [IsAlgClosed k₀] [NeZero (2 : k₀)]

local notation "S" => Spec (CommRingCat.of k₀)
local notation "classOf(" h ")" => (LineBundleClass.mk (IsEffectiveCartier.toInvertibleSheaf h))⁻¹

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {b : Module.Basis (Fin 2) ℤ N} {n : ℕ} [NeZero n]
  {L : Type} [AddCommGroup L] {H : LinearMap.BilinForm ℤ L}
  {d : ZMod n → L}

/-- A signed boundary isometry respecting the periods of two root-free marked
rational surfaces with nef anticanonical boundaries and square-zero target
boundary lifts to an isomorphism. Its action on ordered branches is specified
even for one and two boundary components. -/
theorem MarkedPair.exists_pairIso_of_signed_boundary_isometry
    {P₀ P₁ : MarkedPair k₀ n H}
    [IsRationalOver (P₁.surface ↘ S)]
    (htoric : P₀.boundaryIdeal.HasToricPresentation (P₀.surface ↘ S) b i)
    (hD : P₀.boundaryIdeal.IsEffectiveCartier) (hE : P₁.boundaryIdeal.IsEffectiveCartier)
    (hk₁ : LineBundleClass.mk hE.toInvertibleSheaf =
      LineBundleClass.mk (Scheme.canonicalBundle k₀ P₁.surface 2))
    (hP : P₀.boundaryClass hD = d) (hQ : P₁.boundaryClass hE = d)
    (hn₁ : (classOf(hE)).IsNef k₀ (P₁.surface ↘ S))
    (hsq : Chow.classIntersectionNumber k₀ P₁.surface (classOf(hE)) (classOf(hE)) = 0)
    (g : signedBoundaryIsometryGroup H d)
    (g₁ : ∀ v : irreducibleComponents (P₁.boundaryIdeal.subscheme.singularLocus k₀).blowup,
      (P₁.boundaryIdeal.subscheme.blowupComponent (K := k₀) v).toScheme.genus k₀ = 0)
    (hroot₀ : ∀ z : CodimensionOnePoint P₀.surface,
      Disjoint (closure {(z : P₀.surface)}) P₀.boundaryIdeal.support →
      Chow.classIntersectionNumber k₀ P₀.surface (primeDivisorClass z) (primeDivisorClass z) ≠ -2)
    (hroot₁ : ∀ z : CodimensionOnePoint P₁.surface,
      Disjoint (closure {(z : P₁.surface)}) P₁.boundaryIdeal.support →
      Chow.classIntersectionNumber k₀ P₁.surface (primeDivisorClass z) (primeDivisorClass z) ≠ -2)
    (hper : ∀ x : P₁.boundaryIdeal.boundaryOrthogonal k₀,
      let y := P₀.picardMarking ((toIsometry H d g).val (P₁.picardMarking.symm x.val))
      ∃ hy : y ∈ P₀.boundaryIdeal.boundaryOrthogonal k₀,
        hE.boundaryPeriod g₁ P₁.imageCycle.endpoint_eq (ofAdd x) =
          hD.boundaryPeriod (htoric.genus_blowupComponent_eq_zero hD)
            P₀.imageCycle.endpoint_eq (ofAdd ⟨y, hy⟩) ^ (sign H d g : ℤ)) :
    let hd := hQ ▸ P₁.boundaryClass_injective_of_nef_square_zero hE hn₁ hsq
    ∃ a : P₀.pair ≅ P₁.pair,
      ((boundaryIso a).boundaryCycleAction P₀.cycle P₁.cycle = boundaryAction H d hd (op g)) ∧
      ∀ z, P₀.picardMarking ((toIsometry H d g).val z) =
        Additive.ofMul (pullback (surfaceIso a).hom (P₁.picardMarking z).toMul) := by
  intro hd
  let : IsRationalOver (P₀.surface ↘ S) := by
    obtain ⟨_, ⟨T⟩⟩ := (hasToricPresentation_iff ..).mp htoric
    obtain ⟨_, R, _⟩ := T.exists_marked_reference_fiber hD P₀.imageCycle P₀.marking
    exact R.hasNodalModel.isRationalOver
  have g₀ := htoric.genus_blowupComponent_eq_zero hD
  have hn₀ : (classOf(hD)).IsNef k₀ (P₀.surface ↘ S) := by
    rwa [P₀.isNef_iff_nonneg_boundaryClass hD, hP, ← hQ, ← P₁.isNef_iff_nonneg_boundaryClass hE]
  have hk₀ := htoric.canonicalClass hD P₀.boundaryIdeal_nodal
  let act := boundaryAction H d hd (op g)
  have hact : cycleOrientationSign act = sign H d g :=
    cycleOrientationSign_boundaryAction H d hd g
  let G := (P₁.marking.symm.trans
    (H.isometryGroupEquivIsometryEquiv (toIsometry H d g))).trans P₀.marking
  have hG (z : L) : G (P₁.picardMarking z) = P₀.picardMarking ((toIsometry H d g).val z) := by
    simp only [G, MarkedPair.picardMarking_apply, LinearMap.BilinForm.IsometryEquiv.trans_apply,
      LinearMap.BilinForm.IsometryEquiv.symm_apply_apply,
      LinearMap.BilinForm.coe_isometryGroupEquivIsometryEquiv]
  have hclass j : G (Additive.ofMul (primeDivisorClass
      (P₁.boundaryIdeal.boundaryPrimeEmbedding
        (P₁.imageCycle.boundaryPrimeEquiv hE (cycleVertexPerm act j))))) =
      Additive.ofMul (primeDivisorClass
        (P₀.boundaryIdeal.boundaryPrimeEmbedding (P₀.imageCycle.boundaryPrimeEquiv hD j))) := by
    rw [P₀.boundaryPrimeEmbedding_imageCycle, P₁.boundaryPrimeEmbedding_imageCycle,
      ← P₀.picardMarking_boundaryClass, ← P₁.picardMarking_boundaryClass, hG, hP, hQ,
      toIsometry_apply_boundaryAction H d hd g]
  have hperiod (x : P₁.boundaryIdeal.boundaryOrthogonal k₀)
      (y : P₀.boundaryIdeal.boundaryOrthogonal k₀)
      (hxy : G x.val = y.val) : hE.boundaryPeriod g₁ P₁.imageCycle.endpoint_eq (ofAdd x) =
      hD.boundaryPeriod g₀ P₀.imageCycle.endpoint_eq (ofAdd y) ^
        (cycleOrientationSign act : ℤ) := by
    obtain ⟨hy, hy'⟩ := hper x
    have hval : G x.val =
        P₀.picardMarking ((toIsometry H d g).val (P₁.picardMarking.symm x.val)) := by
      rw [← hG, LinearEquiv.apply_symm_apply]
    have heq : (⟨_, hy⟩ : P₀.boundaryIdeal.boundaryOrthogonal k₀) = y :=
      Subtype.ext (hval.symm.trans hxy)
    simpa only [heq, hact] using hy'
  obtain ⟨e⟩ :=
    exists_pair_iso_of_root_free_signed_boundary_period_of_toric_presentation_of_nef
      k₀ P₀.boundaryIdeal P₀.imageCycle P₁.imageCycle hD hE act G hclass hk₀ hk₁
      (Chow.prime_self_intersection_ne_neg_two_off_boundary k₀ hD hk₀ hroot₀)
      (Chow.prime_self_intersection_ne_neg_two_off_boundary k₀ hE hk₁ hroot₁)
      g₀ g₁ hperiod htoric
      (by simpa only [← hk₀] using hn₀) (by simpa only [← hk₁] using hn₁)
      (by simpa only [← hk₁] using hsq)
  obtain ⟨f, hf, hfB⟩ := NumberedSurfacePair.exists_pairIso_of_signedTorelli e
  refine ⟨f, ?_, fun z ↦ ?_⟩
  · rw [← NumberedSurfacePair.imagePairIso_boundaryAction]
    exact ((SurfacePair.imagePairIso f).boundaryCycleAction_congr
      P₀.imageCycle P₁.imageCycle e.boundaryIso hfB).trans e.boundaryCycleAction_eq
  · rw [hf, e.pullback_eq]
    simp only [ofMul_toMul, hG]

end QPainleve.SignedClusterModularGroup
