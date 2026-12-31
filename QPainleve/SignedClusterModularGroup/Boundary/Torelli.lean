/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LogCalabiYau.Period.Anticanonical
public import QPainleve.SignedClusterModularGroup.Boundary.Restriction
public import QPainleve.AlgebraicGeometry.LogCalabiYau.Numerics

import QPainleve.AlgebraicGeometry.LogCalabiYau.Torelli.Basic

/-!
# Signed Torelli for marked surface pairs

For root-free marked pairs a signed isometry respecting the periods lifts to
an isomorphism with the prescribed Picard pullback and branch action. The proof
uses the root-free form of [Gross, Hacking and Keel's Torelli theorem][GHK].

[GHK]: https://arxiv.org/html/1211.6367v5#S2
-/

public section

open AlgebraicGeometry CategoryTheory DihedralGroup MulOpposite Multiplicative
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData LineBundleClass

namespace QPainleve

open SurfacePair (surfaceIso boundaryIso)
open SignedBoundaryIsometryGroup

variable {k₀ : Type} [Field k₀] [IsAlgClosed k₀] [NeZero (2 : k₀)]

local notation "S" => Spec (CommRingCat.of k₀)

variable {n : ℕ} [NeZero n]
  {L : Type*} [AddCommGroup L] {H : LinearMap.BilinForm ℤ L}
  {d : ZMod n → L}

variable {P₀ P₁ : MarkedPair k₀ n H}

local notation "hD" => P₀.isEffectiveCartier_boundaryIdeal
local notation "hE" => P₁.isEffectiveCartier_boundaryIdeal

/-- A signed boundary isometry respecting the periods of two root-free marked
rational surfaces with nef anticanonical boundaries and square-zero target
boundary lifts to an isomorphism. Its action on ordered branches is specified
even for one and two boundary components. -/
theorem MarkedPair.exists_pairIso_of_signed_boundary_isometry
    [IsRationalOver (P₀.surface ↘ S)] [IsRationalOver (P₁.surface ↘ S)]
    (hk₀ : LineBundleClass.mk (hD).toInvertibleSheaf =
      LineBundleClass.mk (Scheme.canonicalBundle k₀ P₀.surface 2))
    (hk₁ : LineBundleClass.mk (hE).toInvertibleSheaf =
      LineBundleClass.mk (Scheme.canonicalBundle k₀ P₁.surface 2))
    (hP : P₀.boundaryClass = d) (hQ : P₁.boundaryClass = d)
    (hn₁ : P₁.boundaryLineBundleClass.IsNef k₀ (P₁.surface ↘ S))
    (hsq : Chow.classIntersectionNumber k₀ P₁.surface
      P₁.boundaryLineBundleClass P₁.boundaryLineBundleClass = 0)
    (g : signedBoundaryIsometryGroup H d)
    (hroot₀ : ∀ z : CodimensionOnePoint P₀.surface,
      Disjoint (closure {(z : P₀.surface)}) P₀.boundaryIdeal.support →
      Chow.classIntersectionNumber k₀ P₀.surface (primeDivisorClass z) (primeDivisorClass z) ≠ -2)
    (hroot₁ : ∀ z : CodimensionOnePoint P₁.surface,
      Disjoint (closure {(z : P₁.surface)}) P₁.boundaryIdeal.support →
      Chow.classIntersectionNumber k₀ P₁.surface (primeDivisorClass z) (primeDivisorClass z) ≠ -2)
    (hper : ∀ x : H.orthogonal (Submodule.span ℤ (Set.range d)),
      (hE).anticanonicalBoundaryPeriod P₁.cycle hk₁
        (ofAdd (P₁.boundaryOrthogonalMarking hQ x)) =
      (hD).anticanonicalBoundaryPeriod P₀.cycle hk₀
        (ofAdd (P₀.boundaryOrthogonalMarking hP ((signedOrthogonalRestriction H d g).val x)))) :
    let hd := hQ ▸ P₁.boundaryClass_injective_of_nef_square_zero hn₁ hsq
    ∃ a : P₀.pair ≅ P₁.pair,
      ((boundaryIso a).boundaryCycleAction P₀.cycle P₁.cycle =
        boundaryAction H d (fun _ hi ↦ hd hi.eq) (op g)) ∧
      ∀ z, P₀.picardMarking ((toIsometry H d g).val z) =
        Additive.ofMul (pullback (surfaceIso a).hom (P₁.picardMarking z).toMul) := by
  intro hd
  have hn₀ : P₀.boundaryLineBundleClass.IsNef k₀ (P₀.surface ↘ S) := by
    rwa [P₀.isNef_iff_nonneg_boundaryClass, hP, ← hQ, ← P₁.isNef_iff_nonneg_boundaryClass]
  have hrot (i) (hi : Function.Periodic d i) : i = 0 := hd hi.eq
  let act := boundaryAction H d hrot (op g)
  have hact : cycleOrientationSign act = sign H d g :=
    cycleOrientationSign_boundaryAction H d hrot g
  let G := (P₁.marking.symm.trans
    (H.isometryGroupEquivIsometryEquiv (toIsometry H d g))).trans P₀.marking
  have hG (z : L) : G (P₁.picardMarking z) = P₀.picardMarking ((toIsometry H d g).val z) := by
    simp only [G, MarkedPair.picardMarking_apply, LinearMap.BilinForm.IsometryEquiv.trans_apply,
      LinearMap.BilinForm.IsometryEquiv.symm_apply_apply,
      LinearMap.BilinForm.coe_isometryGroupEquivIsometryEquiv]
  let C₀ : CyclePair k₀ n := P₀.toCyclePair hk₀
  let C₁ : CyclePair k₀ n := P₁.toCyclePair hk₁
  have hsq₀ : Chow.classIntersectionNumber k₀ P₀.surface
      P₀.boundaryLineBundleClass P₀.boundaryLineBundleClass = 0 := by
    have h := (P₀.nef_square_zero_iff).mpr
      (by simpa only [hP, ← hQ] using (P₁.nef_square_zero_iff).mp ⟨hn₁, hsq⟩)
    exact h.2
  have hclass j :
      G (Additive.ofMul (primeDivisorClass (C₁.boundaryPrime (cycleVertexPerm act j)))) =
      Additive.ofMul (primeDivisorClass (C₀.boundaryPrime j)) := by
    rw [← P₀.picardMarking_boundaryClass, ← P₁.picardMarking_boundaryClass, hG, hP, hQ,
      toIsometry_apply_boundaryAction H d hrot g]
  have hperiod (x : C₁.boundaryOrthogonal) (y : C₀.boundaryOrthogonal) (hxy : G x.val = y.val) :
      C₁.period (ofAdd x) = C₀.period (ofAdd y) ^ (cycleOrientationSign act : ℤ) := by
    obtain ⟨z, rfl⟩ := (P₁.boundaryOrthogonalMarking hQ).surjective x
    rw [P₁.coe_boundaryOrthogonalMarking_apply, hG] at hxy
    have hy : P₀.boundaryOrthogonalMarking hP ((signedOrthogonalRestriction H d g).val z) =
        (sign H d g : ℤ) • y := by
      apply Subtype.ext
      rw [P₀.coe_boundaryOrthogonalMarking_apply, coe_signedOrthogonalRestriction_apply,
        Units.smul_def, map_zsmul, hxy, Submodule.coe_smul]
    rw [C₁.period_def, C₀.period_def, hper, hy, ofAdd_zsmul, map_zpow, hact]
  obtain ⟨f⟩ := C₀.exists_pairIso_of_root_free_signed_period_of_nef C₁ act G hclass
    (C₀.isRootFree_def.mpr hroot₀) (C₁.isRootFree_def.mpr hroot₁) hperiod
    (C₀.isNefSquareZero_def.mpr ⟨hn₀, hsq₀⟩) (C₁.isNefSquareZero_def.mpr ⟨hn₁, hsq⟩)
  refine ⟨f.val, f.boundaryCycleAction_eq, fun z ↦ ?_⟩
  simp only [f.pullback_eq, ofMul_toMul, hG]

end QPainleve
