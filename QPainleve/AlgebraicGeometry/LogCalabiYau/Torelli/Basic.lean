/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LogCalabiYau.Period.Anticanonical
public import QPainleve.AlgebraicGeometry.LogCalabiYau.Torelli.FromToricModel

import QPainleve.AlgebraicGeometry.Chow.NegativeCurve
import QPainleve.AlgebraicGeometry.LineBundle.Ample
import QPainleve.AlgebraicGeometry.LogCalabiYau.Numerics
import QPainleve.AlgebraicGeometry.LogCalabiYau.ToricModel.Induction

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

## Main declarations

* `Scheme.IdealSheafData.exists_pair_iso_of_root_free_signed_boundary_period`
* `Scheme.IdealSheafData.exists_pair_iso_of_root_free_signed_boundary_period_of_nef`
* `QPainleve.CyclePair.exists_pairIso_of_root_free_signed_period`: signed Torelli on `CyclePair`.
* `QPainleve.CyclePair.exists_pairIso_of_root_free_signed_period_of_nef`: nef square-zero case
  on `CyclePair`.
* `QPainleve.CyclePair.nonempty_signedTorelliPairIso_iff`,
  `QPainleve.CyclePair.nonempty_signedTorelliPairIso_iff_of_nef`, and
  `QPainleve.CyclePair.nonempty_signedTorelliPairIso_iff_of_boundaryOrthogonal_eq_bot`:
  bidirectional signed Torelli characterizations on root-free `CyclePair`s.
* `QPainleve.CyclePair.nonempty_signedTorelliPairIso_one_iff`,
  `QPainleve.CyclePair.nonempty_signedTorelliPairIso_one_iff_of_nef`, and
  `QPainleve.CyclePair.nonempty_signedTorelliPairIso_one_iff_of_boundaryOrthogonal_eq_bot`:
  orientation-preserving (`act = 1`) Global Torelli characterizations.

[GHK]: https://arxiv.org/html/1211.6367v5#S2
-/

public section

open AlgebraicGeometry CategoryTheory DihedralGroup Multiplicative QPainleve
open TauCeti.AlgebraicGeometry TauCeti.Toric LineBundleClass

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {k₀ : Type} [Field k₀] [IsAlgClosed k₀] [NeZero (2 : k₀)]

local notation "S" => Spec (CommRingCat.of k₀)
local notation "g(" X ")" => (X ↘ S)
local notation "K(" X ")" => LineBundleClass.mk (Scheme.canonicalBundle k₀ X 2)
local notation "P(" D "," p ")" => Additive.ofMul (primeDivisorClass (boundaryPrimeEmbedding D p))

variable {X Y : Scheme} [X.Over (Spec (.of k₀))] [Y.Over (Spec (.of k₀))] [X.IsProjectiveOver k₀]
  [Y.IsProjectiveOver k₀] [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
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
  (G : LinearMap.BilinForm.IsometryEquiv
    (Chow.intersectionBilinForm k₀ Y) (Chow.intersectionBilinForm k₀ X))
  (hclass : ∀ j, G P(E,C.boundaryPrimeEquiv hE (cycleVertexPerm act j)) =
    P(D,A.boundaryPrimeEquiv hD j))
  (hcanD : LineBundleClass.mk hD.toInvertibleSheaf =
    LineBundleClass.mk (Scheme.canonicalBundle k₀ X 2))
  (hcanE : LineBundleClass.mk hE.toInvertibleSheaf =
    LineBundleClass.mk (Scheme.canonicalBundle k₀ Y 2))
  (hrootD : ∀ r : CodimensionOnePoint X,
    Disjoint (closure {(r : X)}) D.support →
    Chow.classIntersectionNumber k₀ X (primeDivisorClass r) (primeDivisorClass r) ≠ -2)
  (hrootE : ∀ r : CodimensionOnePoint Y,
    Disjoint (closure {(r : Y)}) E.support →
    Chow.classIntersectionNumber k₀ Y (primeDivisorClass r) (primeDivisorClass r) ≠ -2)
  (hperiod : ∀ (x : E.boundaryOrthogonal k₀) (y : D.boundaryOrthogonal k₀), G x.val = y.val →
    hE.anticanonicalBoundaryPeriod C hcanE (ofAdd x) =
      hD.anticanonicalBoundaryPeriod A hcanD (ofAdd y) ^ (cycleOrientationSign act : ℤ))

include hclass hcanD hcanE hrootD hrootE hperiod

private theorem signedTorelli_of_ample_or_nef
    (hpos : (∃ H : LineBundleClass Y, H.IsAmple ∧ (G (Additive.ofMul H)).toMul.IsAmple) ∨
      ((K(X))⁻¹.IsNef k₀ g(X) ∧ (K(Y))⁻¹.IsNef k₀ g(Y) ∧
        Chow.classIntersectionNumber k₀ Y (K(Y))⁻¹ (K(Y))⁻¹ = 0)) :
    Nonempty (SurfacePair.SignedTorelliPairIso (M := ⟨_, D⟩)
      (N := ⟨_, E⟩) A C G act) := by
  let : Smooth g(X) := SmoothOfRelativeDimension.smooth 2 _
  let : Smooth g(Y) := SmoothOfRelativeDimension.smooth 2 _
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
      k₀ A C hD hE act G hclass hcanD hcanE hrD hrE gD gE hperiod hpres hnefD hnefE hsq

/-- Signed Torelli for anticanonical pairs without internal `(-2)`-curves.
A Picard isometry sending one ample class to an ample class, matching the
specified boundary components and intertwining the signed periods is induced
by a pair isomorphism with the given action on the ordered branches. -/
theorem exists_pair_iso_of_root_free_signed_boundary_period
    {H : LineBundleClass Y} (hH : H.IsAmple) (hGH : (G (Additive.ofMul H)).toMul.IsAmple) :
    Nonempty (SurfacePair.SignedTorelliPairIso (M := ⟨_, D⟩)
      (N := ⟨_, E⟩) A C G act) :=
  signedTorelli_of_ample_or_nef D A C hD hE act G hclass hcanD hcanE hrootD hrootE hperiod
    (Or.inl ⟨H, hH, hGH⟩)

/-- For root-free pairs with nef anticanonical boundary of square zero,
compatibility of the boundary classes and signed periods suffices to realize
the prescribed Picard pullback and branch action. -/
theorem exists_pair_iso_of_root_free_signed_boundary_period_of_nef
    (hnefD : (K(X))⁻¹.IsNef k₀ g(X)) (hnefE : (K(Y))⁻¹.IsNef k₀ g(Y))
    (hsq : Chow.classIntersectionNumber k₀ Y (K(Y))⁻¹ (K(Y))⁻¹ = 0) :
    Nonempty (SurfacePair.SignedTorelliPairIso (M := ⟨_, D⟩)
      (N := ⟨_, E⟩) A C G act) :=
  signedTorelli_of_ample_or_nef D A C hD hE act G hclass hcanD hcanE hrootD hrootE hperiod
    (Or.inr ⟨hnefD, hnefE, hsq⟩)

end AlgebraicGeometry.Scheme.IdealSheafData

namespace QPainleve.CyclePair

variable {k₀ : Type} [Field k₀] [IsAlgClosed k₀] [NeZero (2 : k₀)]
  {n : ℕ} [NeZero n] (P Q : CyclePair k₀ n) (act : DihedralGroup n)
  (G : LinearMap.BilinForm.IsometryEquiv
    (Chow.intersectionBilinForm k₀ Q.surface) (Chow.intersectionBilinForm k₀ P.surface))

/-- Signed Torelli for root-free log Calabi–Yau cycle pairs (ample-class form): a Picard isometry
sending an ample class to an ample class, matching the numbered boundary components, and
intertwining the signed periods is induced by a pair isomorphism realizing the prescribed dihedral
action on the boundary branches. -/
theorem exists_pairIso_of_root_free_signed_period
    (hclass : ∀ j,
      G (Additive.ofMul (primeDivisorClass (Q.boundaryPrime (cycleVertexPerm act j)))) =
        Additive.ofMul (primeDivisorClass (P.boundaryPrime j)))
    (hrootP : P.IsRootFree) (hrootQ : Q.IsRootFree)
    (hperiod : ∀ (x : Q.boundaryOrthogonal) (y : P.boundaryOrthogonal), G x.val = y.val →
      Q.period (ofAdd x) = P.period (ofAdd y) ^ (cycleOrientationSign act : ℤ))
    {H : LineBundleClass Q.surface} (hH : H.IsAmple) (hGH : (G (Additive.ofMul H)).toMul.IsAmple) :
    Nonempty (P.SignedTorelliPairIso Q.toNumberedSurfacePair G act) :=
  P.boundaryIdeal.exists_pair_iso_of_root_free_signed_boundary_period P.cycle Q.cycle
    P.isEffectiveCartier_boundaryIdeal Q.isEffectiveCartier_boundaryIdeal act G
    (fun j ↦ by simpa only [← P.boundaryPrime_def, ← Q.boundaryPrime_def] using hclass j)
    P.anticanonical Q.anticanonical (P.isRootFree_def.mp hrootP) (Q.isRootFree_def.mp hrootQ)
    (fun x y hxy ↦ by simpa only [← P.period_def, ← Q.period_def] using hperiod x y hxy) hH hGH

/-- Signed Torelli for root-free log Calabi–Yau cycle pairs with nef square-zero boundary. -/
theorem exists_pairIso_of_root_free_signed_period_of_nef
    (hclass : ∀ j,
      G (Additive.ofMul (primeDivisorClass (Q.boundaryPrime (cycleVertexPerm act j)))) =
        Additive.ofMul (primeDivisorClass (P.boundaryPrime j)))
    (hrootP : P.IsRootFree) (hrootQ : Q.IsRootFree)
    (hperiod : ∀ (x : Q.boundaryOrthogonal) (y : P.boundaryOrthogonal), G x.val = y.val →
      Q.period (ofAdd x) = P.period (ofAdd y) ^ (cycleOrientationSign act : ℤ))
    (hnefP : P.IsNefSquareZero) (hnefQ : Q.IsNefSquareZero) :
    Nonempty (P.SignedTorelliPairIso Q.toNumberedSurfacePair G act) :=
  P.boundaryIdeal.exists_pair_iso_of_root_free_signed_boundary_period_of_nef P.cycle Q.cycle
    P.isEffectiveCartier_boundaryIdeal Q.isEffectiveCartier_boundaryIdeal act G
    (fun j ↦ by simpa only [← P.boundaryPrime_def, ← Q.boundaryPrime_def] using hclass j)
    P.anticanonical Q.anticanonical (P.isRootFree_def.mp hrootP) (Q.isRootFree_def.mp hrootQ)
    (fun x y hxy ↦ by simpa only [← P.period_def, ← Q.period_def] using hperiod x y hxy)
    (by simpa only [← P.boundaryLineBundleClass_eq_canonical_inv] using
      (P.isNefSquareZero_def.mp hnefP).1)
    (by simpa only [← Q.boundaryLineBundleClass_eq_canonical_inv] using
      (Q.isNefSquareZero_def.mp hnefQ).1)
    (by simpa only [← Q.boundaryLineBundleClass_eq_canonical_inv] using
      (Q.isNefSquareZero_def.mp hnefQ).2)

private theorem signedTorelli_conditions_of_signedTorelliPairIso
    (e : P.SignedTorelliPairIso Q.toNumberedSurfacePair G act) :
    (∀ j,
      G (Additive.ofMul (primeDivisorClass (Q.boundaryPrime (cycleVertexPerm act j)))) =
        Additive.ofMul (primeDivisorClass (P.boundaryPrime j))) ∧
    (∀ (x : Q.boundaryOrthogonal) (y : P.boundaryOrthogonal), G x.val = y.val →
      Q.period (ofAdd x) = P.period (ofAdd y) ^ (cycleOrientationSign act : ℤ)) := by
  refine ⟨fun j ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hmap := P.map_boundaryPrime e.val j
    rw [e.boundaryCycleAction_eq] at hmap
    have hpull := LineBundleClass.pullback_primeDivisorClass_mapOfIsOpenImmersion
      (SurfacePair.surfaceIso e.val).hom (P.boundaryPrime j)
    rw [hmap, e.pullback_eq] at hpull
    exact congrArg Additive.ofMul hpull
  · have hper := P.period_pullback e.val (x := x) (y := y) <| by
      rw [e.pullback_eq, ofMul_toMul, hxy]
    rw [e.boundaryCycleAction_eq] at hper
    have hpow := congrArg (· ^ (cycleOrientationSign act : ℤ)) hper.symm
    rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one] at hpow
    exact hpow

/-- **Signed Torelli characterization (ample-class form).** Between root-free log Calabi–Yau
cycle pairs, a Picard isometry and dihedral branch action are realized by a pair isomorphism if
and only if the isometry matches the numbered boundary classes, intertwines the signed periods,
and sends some ample class to an ample class. -/
theorem nonempty_signedTorelliPairIso_iff (hrootP : P.IsRootFree) (hrootQ : Q.IsRootFree) :
    Nonempty (P.SignedTorelliPairIso Q.toNumberedSurfacePair G act) ↔
      (∀ j,
        G (Additive.ofMul (primeDivisorClass (Q.boundaryPrime (cycleVertexPerm act j)))) =
          Additive.ofMul (primeDivisorClass (P.boundaryPrime j))) ∧
      (∀ (x : Q.boundaryOrthogonal) (y : P.boundaryOrthogonal), G x.val = y.val →
        Q.period (ofAdd x) = P.period (ofAdd y) ^ (cycleOrientationSign act : ℤ)) ∧
      ∃ H : LineBundleClass Q.surface, H.IsAmple ∧ (G (Additive.ofMul H)).toMul.IsAmple := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨hclass, hperiod, H, hH, hGH⟩ ↦
    P.exists_pairIso_of_root_free_signed_period Q act G hclass hrootP hrootQ hperiod hH hGH⟩
  obtain ⟨hclass, hperiod⟩ := signedTorelli_conditions_of_signedTorelliPairIso P Q act G e
  obtain ⟨H, hH⟩ := Scheme.IsProjectiveOver.exists_isAmple k₀ Q.surface
  refine ⟨hclass, hperiod, LineBundleClass.mk H, hH, ?_⟩
  rw [← e.pullback_eq (LineBundleClass.mk H)]
  exact (LineBundleClass.isAmple_pullback_iff_of_isIso (SurfacePair.surfaceIso e.val).hom _).mpr hH

/-- **Signed Torelli characterization (nef square-zero form).** Between root-free log Calabi–Yau
cycle pairs with nef square-zero boundary, a Picard isometry and dihedral branch action are
realized by a pair isomorphism if and only if the isometry matches the numbered boundary classes
and intertwines the signed periods. -/
theorem nonempty_signedTorelliPairIso_iff_of_nef (hrootP : P.IsRootFree) (hrootQ : Q.IsRootFree)
    (hnefP : P.IsNefSquareZero) (hnefQ : Q.IsNefSquareZero) :
    Nonempty (P.SignedTorelliPairIso Q.toNumberedSurfacePair G act) ↔
      (∀ j,
        G (Additive.ofMul (primeDivisorClass (Q.boundaryPrime (cycleVertexPerm act j)))) =
          Additive.ofMul (primeDivisorClass (P.boundaryPrime j))) ∧
      (∀ (x : Q.boundaryOrthogonal) (y : P.boundaryOrthogonal), G x.val = y.val →
        Q.period (ofAdd x) = P.period (ofAdd y) ^ (cycleOrientationSign act : ℤ)) :=
  ⟨fun ⟨e⟩ ↦ signedTorelli_conditions_of_signedTorelliPairIso P Q act G e,
    fun ⟨hclass, hperiod⟩ ↦ P.exists_pairIso_of_root_free_signed_period_of_nef Q act G
      hclass hrootP hrootQ hperiod hnefP hnefQ⟩

/-- **Signed Torelli when `D^⊥ = ⊥`** (in particular for toric pairs and pairs with at most one
internal blow-up): root-freeness and period compatibility hold automatically, so matching the
numbered boundary classes and preserving an ample class is both necessary and sufficient. -/
theorem nonempty_signedTorelliPairIso_iff_of_boundaryOrthogonal_eq_bot
    (hbotP : P.boundaryOrthogonal = ⊥) (hbotQ : Q.boundaryOrthogonal = ⊥) :
    Nonempty (P.SignedTorelliPairIso Q.toNumberedSurfacePair G act) ↔
      (∀ j,
        G (Additive.ofMul (primeDivisorClass (Q.boundaryPrime (cycleVertexPerm act j)))) =
          Additive.ofMul (primeDivisorClass (P.boundaryPrime j))) ∧
      ∃ H : LineBundleClass Q.surface, H.IsAmple ∧ (G (Additive.ofMul H)).toMul.IsAmple := by
  rw [P.nonempty_signedTorelliPairIso_iff Q act G
    (P.isRootFree_of_boundaryOrthogonal_eq_bot hbotP)
    (Q.isRootFree_of_boundaryOrthogonal_eq_bot hbotQ)]
  refine ⟨fun ⟨hclass, _, hH⟩ ↦ ⟨hclass, hH⟩, fun ⟨hclass, hH⟩ ↦ ⟨hclass, ?_, hH⟩⟩
  intro x y _
  simp [P.period_eq_one_of_boundaryOrthogonal_eq_bot hbotP,
    Q.period_eq_one_of_boundaryOrthogonal_eq_bot hbotQ]

/-- **Orientation-preserving Global Torelli (ample-class form).** Between root-free cycle pairs,
a Picard isometry is induced by an isomorphism of oriented cycle pairs (`act = 1`) iff it fixes
each numbered boundary class, intertwines the period characters, and sends an ample class to an
ample class. -/
theorem nonempty_signedTorelliPairIso_one_iff (hrootP : P.IsRootFree) (hrootQ : Q.IsRootFree) :
    Nonempty (P.SignedTorelliPairIso Q.toNumberedSurfacePair G 1) ↔
      (∀ j,
        G (Additive.ofMul (primeDivisorClass (Q.boundaryPrime j))) =
          Additive.ofMul (primeDivisorClass (P.boundaryPrime j))) ∧
      (∀ (x : Q.boundaryOrthogonal) (y : P.boundaryOrthogonal), G x.val = y.val →
        Q.period (ofAdd x) = P.period (ofAdd y)) ∧
      ∃ H : LineBundleClass Q.surface, H.IsAmple ∧ (G (Additive.ofMul H)).toMul.IsAmple := by
  simpa only [map_one, Equiv.Perm.one_apply, Units.val_one, zpow_one] using
    P.nonempty_signedTorelliPairIso_iff Q 1 G hrootP hrootQ

/-- **Orientation-preserving Global Torelli (nef square-zero form).** Between root-free cycle pairs
with nef square-zero boundary, a Picard isometry is induced by an isomorphism of oriented cycle
pairs (`act = 1`) iff it fixes each numbered boundary class and intertwines the period characters.
-/
theorem nonempty_signedTorelliPairIso_one_iff_of_nef (hrootP : P.IsRootFree) (hrootQ : Q.IsRootFree)
    (hnefP : P.IsNefSquareZero) (hnefQ : Q.IsNefSquareZero) :
    Nonempty (P.SignedTorelliPairIso Q.toNumberedSurfacePair G 1) ↔
      (∀ j,
        G (Additive.ofMul (primeDivisorClass (Q.boundaryPrime j))) =
          Additive.ofMul (primeDivisorClass (P.boundaryPrime j))) ∧
      (∀ (x : Q.boundaryOrthogonal) (y : P.boundaryOrthogonal), G x.val = y.val →
        Q.period (ofAdd x) = P.period (ofAdd y)) := by
  simpa only [map_one, Equiv.Perm.one_apply, Units.val_one, zpow_one] using
    P.nonempty_signedTorelliPairIso_iff_of_nef Q 1 G hrootP hrootQ hnefP hnefQ

/-- **Orientation-preserving Global Torelli when `D^⊥ = ⊥`.** Between cycle pairs with trivial
boundary orthogonal complement, a Picard isometry is induced by an orientation-preserving pair
isomorphism (`act = 1`) iff it fixes each numbered boundary class and sends an ample class to an
ample class. -/
theorem nonempty_signedTorelliPairIso_one_iff_of_boundaryOrthogonal_eq_bot
    (hbotP : P.boundaryOrthogonal = ⊥) (hbotQ : Q.boundaryOrthogonal = ⊥) :
    Nonempty (P.SignedTorelliPairIso Q.toNumberedSurfacePair G 1) ↔
      (∀ j,
        G (Additive.ofMul (primeDivisorClass (Q.boundaryPrime j))) =
          Additive.ofMul (primeDivisorClass (P.boundaryPrime j))) ∧
      ∃ H : LineBundleClass Q.surface, H.IsAmple ∧ (G (Additive.ofMul H)).toMul.IsAmple := by
  simpa only [map_one, Equiv.Perm.one_apply] using
    P.nonempty_signedTorelliPairIso_iff_of_boundaryOrthogonal_eq_bot Q 1 G hbotP hbotQ

end QPainleve.CyclePair
