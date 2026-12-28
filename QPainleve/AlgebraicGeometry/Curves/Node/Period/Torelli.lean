/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.Node.Period.Anticanonical
public import QPainleve.Geometry.Toric.Fan.Picard.Period.Torelli

import QPainleve.AlgebraicGeometry.Chow.NegativeCurve
import QPainleve.Geometry.Toric.Fan.Presentation.Induction

/-!
# Signed Torelli for root-free anticanonical pairs

A Picard isometry matching the boundary classes and signed periods and taking an
ample class to an ample class lifts to a pair isomorphism. The isomorphism
realizes the given dihedral action on the branches, including for boundaries
with one or two components. For nef boundaries of square zero, the ample-class
condition follows from the boundary class comparison.

The anticanonical period uses the given numbering for the branch order. A toric
presentation proves that all normalized components have genus zero, including
the one-component case. No choice of presentation enters the character.

The proof combines toric presentation existence and the ordered reconstruction
for a torically presented source. This gives the root-free case of
[Gross, Hacking and Keel, Theorem 1.8][GHK].

[GHK]: https://arxiv.org/html/1211.6367v5#S2
-/

public section

open AlgebraicGeometry CategoryTheory DihedralGroup Multiplicative QPainleve
open TauCeti.AlgebraicGeometry TauCeti.Toric LineBundleClass

open scoped QPainleve.RationalSurface

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {k₀ : Type} [Field k₀] [IsAlgClosed k₀] [NeZero (2 : k₀)]

local notation "S" => Spec (CommRingCat.of k₀)
local notation "g(" X ")" => (X ↘ S)
local notation "K(" X ")" => LineBundleClass.mk (Scheme.canonicalBundle k₀ X 2)
local notation "P(" D "," p ")" => Additive.ofMul (primeDivisorClass (boundaryPrimeEmbedding D p))

variable {X Y : Scheme} [X.Over (Spec (.of k₀))] [Y.Over (Spec (.of k₀))] [X.IsProjectiveOver k₀]
  [Y.IsProjectiveOver k₀]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k₀))] [SmoothOfRelativeDimension 2 (Y ↘ Spec
    (.of k₀))]
  [Scheme.IsRationalOver (X ↘ Spec (.of k₀))] [Scheme.IsRationalOver (Y ↘ Spec (.of k₀))]
  (D : X.IdealSheafData) {E : Y.IdealSheafData}
  [PrestableFamily (D.subscheme ↘ Spec (.of k₀))] [PrestableFamily (E.subscheme ↘ Spec (.of k₀))]
  {n : ℕ} [NeZero n] {ι κ : Type}
  {p : ι → (D.subscheme ↘ Spec (.of k₀)).smoothLocus} {q : κ →
    (E.subscheme ↘ Spec (.of k₀)).smoothLocus}
  (A : Scheme.NodalCycleNumbering p n) (C : Scheme.NodalCycleNumbering q n)
  (hD : D.IsEffectiveCartier) (hE : E.IsEffectiveCartier)
  (act : DihedralGroup n)

variable
  (G : withRationalSurface[k₀,X,withRationalSurface[k₀,Y,LinearMap.BilinForm.IsometryEquiv
      (Chow.intersectionBilinForm k₀ Y) (Chow.intersectionBilinForm k₀ X)]])
  (hclass : withRationalSurface[k₀,X,withRationalSurface[k₀,Y,∀ j, G P(E,C.boundaryPrimeEquiv hE
    (cycleVertexPerm act j)) =
    P(D,A.boundaryPrimeEquiv hD j)]])
  (hcanD : LineBundleClass.mk hD.toInvertibleSheaf =
    LineBundleClass.mk (Scheme.canonicalBundle k₀ X 2))
  (hcanE : LineBundleClass.mk hE.toInvertibleSheaf =
    LineBundleClass.mk (Scheme.canonicalBundle k₀ Y 2))
  (hrootD : withRationalSurface[k₀,X,∀ r : CodimensionOnePoint X,
    Disjoint (closure {(r : X)}) D.support →
    Chow.classIntersectionNumber k₀ X (primeDivisorClass r) (primeDivisorClass r) ≠ -2])
  (hrootE : withRationalSurface[k₀,Y,∀ r : CodimensionOnePoint Y,
    Disjoint (closure {(r : Y)}) E.support →
    Chow.classIntersectionNumber k₀ Y (primeDivisorClass r) (primeDivisorClass r) ≠ -2])
  (hperiod : withRationalSurface[k₀,X,withRationalSurface[k₀,Y,∀ (x : E.boundaryOrthogonal k₀)
    (y : D.boundaryOrthogonal k₀), G x.val = y.val →
    hE.anticanonicalBoundaryPeriod C hcanE (ofAdd x) =
      hD.anticanonicalBoundaryPeriod A hcanD (ofAdd y) ^ (cycleOrientationSign act : ℤ)]])

include hclass hcanD hcanE hrootD hrootE hperiod

private theorem signedTorelli_of_ample_or_nef
    (hpos : (∃ H : LineBundleClass Y, H.IsAmple ∧ (G (Additive.ofMul H)).toMul.IsAmple) ∨
      ((K(X))⁻¹.IsNef k₀ g(X) ∧ (K(Y))⁻¹.IsNef k₀ g(Y) ∧
        Chow.classIntersectionNumber k₀ Y (K(Y))⁻¹ (K(Y))⁻¹ = 0)) :
    withRationalSurface[k₀,X,withRationalSurface[k₀,Y,
      Nonempty (SurfacePair.SignedTorelliPairIso (M := .ofBoundary D)
        (N := .ofBoundary E) A C G act)]] :=
  withRationalSurface[k₀,X,withRationalSurface[k₀,Y,by
  have hpres := D.hasToricPresentation_of_anticanonical_cycle k₀ (Pi.basisFun ℤ (Fin 2))
    (isIntegralLattice_intCast 2) A hD hcanD
  have gD := hpres.genus_blowupComponent_eq_zero hD
  have gE := hE.genus_blowupComponent_eq_zero_of_anticanonical C hcanE
  rw [hE.anticanonicalBoundaryPeriod_eq_boundaryPeriod C hcanE gE,
    hD.anticanonicalBoundaryPeriod_eq_boundaryPeriod A hcanD gD] at hperiod
  have hrD := Chow.prime_self_intersection_ne_neg_two_off_boundary k₀ hD hcanD hrootD
  have hrE := Chow.prime_self_intersection_ne_neg_two_off_boundary k₀ hE hcanE hrootE
  rcases hpos with ⟨H, hH, hGH⟩ | ⟨hnefD, hnefE, hsq⟩
  · exact D.exists_pair_iso_of_root_free_signed_boundary_period_of_toric_presentation
      k₀ A C hD hE act G hclass hcanD hcanE hrD hrE gD gE hperiod hpres hH hGH
  · exact D.exists_pair_iso_of_root_free_signed_boundary_period_of_toric_presentation_of_nef
      k₀ A C hD hE act G hclass hcanD hcanE hrD hrE gD gE hperiod hpres hnefD hnefE hsq]]

/-- Signed Torelli for anticanonical pairs without internal `(-2)`-curves.
A Picard isometry sending one ample class to an ample class, matching the
specified boundary components and intertwining the signed periods is induced
by a pair isomorphism with the given action on the ordered branches. -/
theorem exists_pair_iso_of_root_free_signed_boundary_period
    {H : LineBundleClass Y} (hH : H.IsAmple) (hGH : (G (Additive.ofMul H)).toMul.IsAmple) :
    withRationalSurface[k₀,X,withRationalSurface[k₀,Y,
      Nonempty (SurfacePair.SignedTorelliPairIso (M := .ofBoundary D)
        (N := .ofBoundary E) A C G act)]] :=
  signedTorelli_of_ample_or_nef D A C hD hE act G hclass hcanD hcanE hrootD hrootE hperiod
    (Or.inl ⟨H, hH, hGH⟩)

/-- For root-free pairs with nef anticanonical boundary of square zero,
compatibility of the boundary classes and signed periods suffices to realize
the prescribed Picard pullback and branch action. -/
theorem exists_pair_iso_of_root_free_signed_boundary_period_of_nef
    (hnefD : (K(X))⁻¹.IsNef k₀ g(X)) (hnefE : (K(Y))⁻¹.IsNef k₀ g(Y))
    (hsq : Chow.classIntersectionNumber k₀ Y (K(Y))⁻¹ (K(Y))⁻¹ = 0) :
    withRationalSurface[k₀,X,withRationalSurface[k₀,Y,
      Nonempty (SurfacePair.SignedTorelliPairIso (M := .ofBoundary D)
        (N := .ofBoundary E) A C G act)]] :=
  signedTorelli_of_ample_or_nef D A C hD hE act G hclass hcanD hcanE hrootD hrootE hperiod
    (Or.inr ⟨hnefD, hnefE, hsq⟩)

end AlgebraicGeometry.Scheme.IdealSheafData
