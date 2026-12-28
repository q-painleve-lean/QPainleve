/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.SurfacePair.Classes
public import QPainleve.AlgebraicGeometry.SurfacePair.Boundary

/-!
# Picard classes of a packaged numbered boundary

The reference marking identifies the marked boundary classes with the classes
of the original numbered prime divisors.
-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData

namespace QPainleve

universe u v

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)

variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))] [IsIntegral X]
  [X.IsProjectiveOver K] [SmoothOfRelativeDimension 2 (X ↘ Spec (CommRingCat.of K))]

/-- A prestable closed boundary on a smooth projective integral surface is Cartier. -/
theorem SurfacePair.isEffectiveCartier_of_prestable (D : X.IdealSheafData)
    [PrestableFamily (D.subscheme ↘ S)] : D.IsEffectiveCartier := by
  have h := (SurfacePair.ofBoundary (K := K) D).isEffectiveCartier_boundaryIdeal
  rwa [SurfacePair.ofBoundary_boundaryIdeal] at h

variable [IsSepClosed K]
  {n : ℕ} [NeZero n]
  {L : Type v} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}

/-- Packaging a numbered Cartier boundary preserves each ambient prime. -/
@[simp] theorem NumberedSurfacePair.boundaryPrime_ofBoundary (D : X.IdealSheafData)
    [PrestableFamily (D.subscheme ↘ S)]
    (A : Scheme.NodalCycleNumbering (X := D.subscheme)
      (Empty.elim : Empty → (D.subscheme ↘ S).smoothLocus) n)
    (j : ZMod n) :
    letI : IsNoetherian X := isNoetherian_of_finiteType (X ↘ S)
    let M := NumberedSurfacePair.ofBoundary D A
    M.boundaryPrime j =
      D.boundaryPrimeEmbedding
        (A.boundaryPrimeEquiv (SurfacePair.isEffectiveCartier_of_prestable (K := K) D) j) := by
  let : IsNoetherian X := isNoetherian_of_finiteType (X ↘ S)
  intro M
  apply Subtype.ext
  rw [M.coe_boundaryPrime, coe_boundaryPrimeEmbedding,
    NodalCycleNumbering.boundaryPrimeEquiv_apply_val]
  rfl

open MarkedPair

/-- The boundary class obtained by packaging a numbered Cartier divisor is the inverse
marking of the class of the original numbered prime divisor. -/
theorem MarkedPair.boundaryClass_ofBoundary (D : X.IdealSheafData)
    [PrestableFamily (D.subscheme ↘ S)]
    (A : Scheme.NodalCycleNumbering (X := D.subscheme)
      (Empty.elim : Empty → (D.subscheme ↘ S).smoothLocus) n)
    (μ : B.IsometryEquiv (Chow.intersectionBilinForm K X))
    (j : ZMod n) :
    letI : IsNoetherian X := isNoetherian_of_finiteType (X ↘ S)
    letI := (X ↘ S).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
    let M := ofBoundary D A μ
    M.boundaryClass j =
      μ.symm (Additive.ofMul (LineBundleClass.primeDivisorClass
        (D.boundaryPrimeEmbedding
        (A.boundaryPrimeEquiv (SurfacePair.isEffectiveCartier_of_prestable (K := K) D) j)))) := by
  let : IsNoetherian X := isNoetherian_of_finiteType (X ↘ S)
  let M := ofBoundary D A μ
  apply μ.injective
  simp only [LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv]
  rw [← ofBoundary_picardMarking D A μ, M.picardMarking_boundaryClass,
    NumberedSurfacePair.boundaryPrime_ofBoundary D A j]
  exact (μ.apply_symm_apply _).symm

end QPainleve
