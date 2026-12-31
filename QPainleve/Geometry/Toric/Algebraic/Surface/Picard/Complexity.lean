/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Nodal.Complexity
public import QPainleve.AlgebraicGeometry.Curves.Node.CycleAction
public import QPainleve.AlgebraicGeometry.Modules.Differentials.Canonical
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Prime
public import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.FiniteFanScheme
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.ClassGroup
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic

import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Basic
import QPainleve.AlgebraicGeometry.Curves.Node.NumberedPrime
import QPainleve.Geometry.Toric.Algebraic.BaseChange.Fan.Basic

/-!
# The number of internal centers in a toric presentation

Boundary complexity counts the internal centers of any ordered toric presentation,
including repeated centers. The toric Picard sequence gives the starting rank,
and the Picard marking adds one coordinate per internal blowup. The strict ray
divisors account for all boundary primes. Nodal blowups preserve complexity,
so the count also holds on the original surface.

See Friedman, *On the geometry of anticanonical pairs*, Lemmas 1.2 and 2.2, for
the charge and its behavior under internal and corner blowups.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry.BlowupTower TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

universe u

variable (K : Type u) [Field K]

section

variable [PerfectField K]
variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}
  (hΦ : Φ.IsRegular) (b : Module.Basis (Fin 2) ℤ N)
  {n : ℕ} (s : Fin n → Φ.Ray) (c : Fin n → Kˣ)

local notation "P" => internalBlowupTower K b s c
local notation "B" => Scheme.Hom.ker (WithBoundary.boundaryι (Sigma.snd P))
local notation "rankTwo" => (Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2))

include hΦ in
/-- The strict-transform boundary of the ordered internal blowup model has one prime
for each original ray, including when some centers are infinitely near. -/
theorem ncard_boundaryPrimes_internalBlowupTower :
    (B).boundaryPrimes.ncard = Nat.card Φ.Ray := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (internalBlowupBoundaryPrimeEquiv K hΦ b s c).symm

include hΦ in
/-- The boundary complexity of the ordered toric blowup model equals its number of centers. -/
theorem hasBoundaryComplexity_internalBlowupTower (hc : Φ.IsComplete) :
    (B).HasBoundaryComplexity n := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  have h := hc.finrank_lineBundleClass_add_finrank K hΦ
  rw [rankTwo] at h
  let : SmoothOfRelativeDimension 2 ((Φ.finiteFanScheme K) ↘ Spec (.of K)) := by
    rw [finiteFanScheme_over K]
    exact rankTwo ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec K
  let := Fintype.ofFinite Φ.Ray
  let : Module.Finite ℤ (Additive (LineBundleClass (Φ.finiteFanScheme K))) :=
    Module.Finite.of_surjective (Φ.rayChartDivisorToPicard K hΦ).toIntLinearMap
      (Φ.rayChartDivisorToPicard_surjective K hΦ)
  have : Smooth ((Φ.finiteFanScheme K) ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 2 _
  have := TauCeti.AlgebraicGeometry.IsRegular.of_smooth ((Φ.finiteFanScheme K) ↘ Spec (.of K))
  have hT := (isClosedPointTower_internalBlowupTower K b s c).isRegularPointTower
    ((Φ.finiteFanScheme K) ↘ Spec (.of K))
  have := hT.moduleFinite_picard
  have hfin := Set.finite_coe_iff.mp (Finite.of_equiv _
    (internalBlowupBoundaryPrimeEquiv K hΦ b s c))
  rw [hasBoundaryComplexity_iff_of_finite hfin, ncard_boundaryPrimes_internalBlowupTower K hΦ b s c,
    hT.finrank_picard, ← h]
  push_cast
  ring

variable {X Y : Scheme.{u}} [IsNoetherian X] [IsIntegral X] [X.Over (Spec (.of K))]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]
  {A : X.IdealSheafData} {d : ℕ} {U : TauCeti.AlgebraicGeometry.BlowupTower X d Y}

include hΦ in
/-- The complexity of a pair with a specified toric presentation counts its internal
centers. The nodal tower and the internal tower may each be empty. -/
theorem hasBoundaryComplexity_length_of_toricPresentation (hc : Φ.IsComplete)
    (hU : IsNodalBoundaryTower A (X ↘ Spec (.of K)) (𝟙 X) U)
    (e : Y ≅ (P).1) (he : ((A.comap U.toBase).comap e.inv).support = (B).support) :
    A.HasBoundaryComplexity n := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  rw [← hU.hasBoundaryComplexity_comap, ← hasBoundaryComplexity_comap_iso e.symm, Iso.symm_hom,
    hasBoundaryComplexity_eq_of_support_eq he]
  exact hasBoundaryComplexity_internalBlowupTower K hΦ b s c hc

end

variable [IsAlgClosed K]

local notation "S" => Spec (CommRingCat.of K)
local notation "K[" X "]" => LineBundleClass.mk (Scheme.canonicalBundle K X 2)
local notation "δ[" h "]" => (LineBundleClass.mk (IsEffectiveCartier.toInvertibleSheaf h))⁻¹

/-- A toric presentation of a numbered square-zero anticanonical cycle on a smooth
projective rational surface has `12 - n` internal centers, where `n`
is the number of boundary components. -/
theorem centerCount_eq_of_square_zero
    {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {b : Module.Basis (Fin 2) ℤ N}
    {X : Scheme.{u}} [X.Over S] [X.IsProjectiveOver K]
    [SmoothOfRelativeDimension 2 (X ↘ S)] [Scheme.IsRationalOver (X ↘ S)]
    {D : X.IdealSheafData} [PrestableFamily (D.subscheme ↘ S)]
    {n : ℕ} [NeZero n]
    {Φ : Fan i} (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) {r k : ℕ}
    (s : Fin r → Φ.Ray) (u : Fin r → Kˣ) {W : Scheme.{u}}
    {T : TauCeti.AlgebraicGeometry.BlowupTower X k W}
    (hT : IsNodalBoundaryTower D (X ↘ S) (𝟙 X) T)
    (e : (internalBlowupTower K b s u).1 ≅ W)
    (hker : ((D.comap T.toBase).radical).comap e.hom =
      (internalBlowupTower K b s u).2.boundaryι.ker)
    (A : Scheme.NodalCycleNumbering (k := K) (X := D.subscheme)
      (Empty.elim : Empty → (D.subscheme ↘ S).smoothLocus) n)
    (hD : D.IsEffectiveCartier) (hcan : LineBundleClass.mk hD.toInvertibleSheaf = K[X])
    (hsq : Chow.classIntersectionNumber K X δ[hD] δ[hD] = 0) : r = 12 - n := by
  let : Smooth (X ↘ S) := SmoothOfRelativeDimension.smooth 2 _
  let : IsIntegral X := Scheme.IsRationalOver.isIntegral_of_smooth (f := X ↘ S) inferInstance
  let : IsNoetherian X := isNoetherian_of_finiteType (X ↘ S)
  have hcount := hasBoundaryComplexity_length_of_toricPresentation K hΦ b s u hc hT
    e.symm (by
      simpa only [Iso.symm_inv, support_comap, support_radical] using
        congrArg Scheme.IdealSheafData.support hker)
  have hcard : D.boundaryPrimes.ncard = n := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (A.boundaryPrimeEquiv hD), Nat.card_zmod]
  have hz : Chow.classIntersectionNumber K X K[X] K[X] = 0 := by
    rw [congrArg Inv.inv hcan] at hsq
    let k := Additive.ofMul K[X]
    have hneg : Chow.intersectionBilinForm K X (-k) (-k) = 0 := by
      simpa only [k, Chow.intersectionBilinForm_apply, toMul_neg, toMul_ofMul] using hsq
    simpa only [LinearMap.BilinForm.neg_left, LinearMap.BilinForm.neg_right, neg_neg,
      k, Chow.intersectionBilinForm_apply, toMul_ofMul] using hneg
  have hrank := Chow.finrank_picard_add_canonical_square_of_isRationalOver K X
  rw [hz, add_zero] at hrank
  have hcount := hcount.eq
  rw [hcard, hrank] at hcount
  omega

end TauCeti.Toric.Fan
