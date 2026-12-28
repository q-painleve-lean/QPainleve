/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.SurfacePair.Numerics
public import QPainleve.SignedClusterModularGroup.Realization.Surjectivity.Periods

import QPainleve.SignedClusterModularGroup.Realization.Anticanonical
import QPainleve.SignedClusterModularGroup.Realization.NodalFiber
import QPainleve.SignedClusterModularGroup.Boundary.Torelli
import QPainleve.AlgebraicGeometry.SurfacePair.RationalSurface

/-!
# Realizing signed Picard actions at generic centers

For a fixed marked toric presentation, choose two root-free fibers with compatible
periods and use signed Torelli to realize a prescribed Picard action by a pair
isomorphism. The centers work for every finite word, so the source center already
lies in the domain of a word subsequently read from the change of projections.
The boundary marking transports the numerical conditions from a single fiber.

The construction uses the toric center formula and the root-free form of Torelli
from Gross, Hacking and Keel.
[Proposition 2.9](https://arxiv.org/html/1211.6367v5#S2),
[Theorem 1.8](https://arxiv.org/html/1211.6367v5#S1.Thmtheorem8).
-/

public section

open AlgebraicGeometry CategoryTheory MulOpposite Quiver
open QPainleve.CharacterTorus QPainleve.Cluster
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Toric
open Scheme Scheme.IdealSheafData

namespace QPainleve.SignedClusterModularGroup.CompleteToricPresentation

variable {k₀ : Type} [Field k₀] [IsAlgClosed k₀] [Uncountable k₀] [NeZero (2 : k₀)]

open GeometricRealization (Point)
open SurfacePair (boundaryIso surfaceIso)
open SignedBoundaryIsometryGroup

local notation "S" => Spec (CommRingCat.of k₀)
local notation "Centers[" r "]" => Over.mk (structureMap k₀ (Fin r → ℤ))
local notation "XTor[" r "]" => scheme k₀ (Fin r →₀ ℤ)

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {b : Module.Basis (Fin 2) ℤ N} {r n : ℕ} [NeZero n]
  {L γ : Type} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
  {M : Point (Over.mk (QPainleve.CharacterTorus.structureMap k₀ (Fin r → ℤ))) →
    MarkedSurface k₀ n B (QPainleve.CharacterTorus.scheme k₀ (Fin r →₀ ℤ))}

/-- Every signed boundary isometry of a marked toric presentation with primitive nef
square-zero boundary is the Picard pullback of a pair isomorphism between two root-free
fibers. Both centers lie in every word's noncollision open. The isomorphism induces the
forward boundary action on ordered branches, including for one and two components. -/
theorem exists_root_free_pair_iso_of_signed_boundary_isometry
    (Q : CompleteToricPresentation k₀ i b r L γ) {E : SkewExchangeMatrix (Fin r)}
    (P : ChargeSeed E N) (hcharge : P.charge.ker ≤ (Fan.rayChargeMap Q.rays).ker)
    {d : ZMod n → L} (hmark : ∀ c, (M c).boundaryClass = d)
    {c : Point Centers[r]} (href : Q.HasNodalModel c (M c))
    (hprim : IsPrimitive (Additive.ofMul (M c).boundaryLineBundleClass))
    (hnef : (M c).boundaryLineBundleClass.IsNef k₀ ((M c).surface ↘ S))
    (hsq : Chow.classIntersectionNumber k₀ (M c).surface
      (M c).boundaryLineBundleClass (M c).boundaryLineBundleClass = 0)
    (hmodels : ∀ c' : Point Centers[r],
      c'.left (default : S) ∈ (Path.nil : Word E E).centerOpen k₀ P → Q.HasNodalModel c' (M c'))
    (g : signedBoundaryIsometryGroup B d) :
    let hd := hmark c ▸ (M c).boundaryClass_injective_of_nef_square_zero hnef hsq
    ∃ c₀ c₁ : Point Centers[r], Q.HasNodalModel c₀ (M c₀) ∧ Q.HasNodalModel c₁ (M c₁) ∧
      (∀ ⦃C : SkewExchangeMatrix (Fin r)⦄ (w : Word E C),
        c₀.left (default : S) ∈ w.centerOpen k₀ P ∧ c₁.left (default : S) ∈ w.centerOpen k₀ P) ∧
      IsPrimitive (Additive.ofMul (M c₀).boundaryLineBundleClass) ∧
      (M c₀).boundaryLineBundleClass.IsNef k₀ ((M c₀).surface ↘ S) ∧
      Chow.classIntersectionNumber k₀ (M c₀).surface
        (M c₀).boundaryLineBundleClass (M c₀).boundaryLineBundleClass = 0 ∧
      (∀ z : CodimensionOnePoint (M c₀).surface,
        ¬Disjoint (closure {(z : (M c₀).surface)})
          ((M c₀).boundaryIdeal.support : Set (M c₀).surface)) ∧
      (∀ z : CodimensionOnePoint (M c₁).surface,
        ¬Disjoint (closure {(z : (M c₁).surface)})
          ((M c₁).boundaryIdeal.support : Set (M c₁).surface)) ∧
      ∃ e : (M c₀).pair ≅ (M c₁).pair,
        ((boundaryIso e).boundaryCycleAction (M c₀).cycle (M c₁).cycle =
           boundaryAction B d (fun _ hi ↦ hd hi.eq) (op g)) ∧
        ∀ z, (M c₀).picardMarking ((toIsometry B d g).val z) =
          Additive.ofMul
            (LineBundleClass.pullback (surfaceIso e).hom ((M c₁).picardMarking z).toMul) := by
  let : IsRationalOver ((M c).surface ↘ S) := href.isRationalOver
  let : B.IsPerfPair := (M c).isPerfPair_of_isRationalOver
  obtain ⟨c₀, c₁, hm₀, hm₁, hword, hroot₀, hroot₁, hg₀, hg₁, hperiod⟩ :=
    Q.exists_root_free_fibers_with_compatible_periods P hcharge hmark g hmodels
  have hnum (c' : Point Centers[r]) :=
    ((M c).primitive_nef_square_zero_iff_of_boundaryClass_eq
      (M c').toMarkedPair
      (fun j ↦ congrFun ((hmark c).trans (hmark c').symm) j)).mp ⟨hprim, hnef, hsq⟩
  obtain ⟨hprim₀, hnef₀, hsq₀⟩ := hnum c₀
  obtain ⟨_, hnef₁, hsq₁⟩ := hnum c₁
  let := hm₀.isRationalOver
  let := hm₁.isRationalOver
  refine ⟨c₀, c₁, hm₀, hm₁, fun _ w ↦ hword w, hprim₀, hnef₀, hsq₀, hroot₀, hroot₁,
    MarkedPair.exists_pairIso_of_signed_boundary_isometry
      (P₀ := (M c₀).toMarkedPair) (P₁ := (M c₁).toMarkedPair)
      (hm₀.canonicalClass) (hm₁.canonicalClass)
      (hmark c₀) (hmark c₁) hnef₁ hsq₁ g
      (fun z hz ↦ (hroot₀ z hz).elim) (fun z hz ↦ (hroot₁ z hz).elim) ?_⟩
  rw [(M c₁).isEffectiveCartier_boundaryIdeal.anticanonicalBoundaryPeriod_eq_boundaryPeriod _ _ hg₁,
    (M c₀).isEffectiveCartier_boundaryIdeal.anticanonicalBoundaryPeriod_eq_boundaryPeriod _ _ hg₀]
  exact hperiod

end QPainleve.SignedClusterModularGroup.CompleteToricPresentation
