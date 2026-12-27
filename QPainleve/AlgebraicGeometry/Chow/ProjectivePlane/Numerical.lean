/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Chow.ProjectivePlane.Basic
public import QPainleve.AlgebraicGeometry.Chow.SurfaceIntersection
public import QPainleve.AlgebraicGeometry.Cohomology.ProjectiveSpace.EulerCharacteristic
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Canonical
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Integral
import TauCeti.LinearAlgebra.Matrix.Dual.Basic

/-!
# Numerical invariants of the projective plane

The canonical class has Picard coordinate `-3`. With the intersection pairing and Euler
characteristic in the hyperplane coordinate, this gives the canonical square and the
projective-plane case of Riemann–Roch ([Hacking, *Compact Complex Surfaces*, Theorem 5.2][Hacking]).
The rank-one Picard pairing is unimodular, and the structure sheaf has Euler characteristic one.

[Hacking]: https://paulhacking.github.io/surfaces.pdf#page=30
-/

public section

open AlgebraicGeometry QPainleve
open TauCeti.SymmetricAlgebra

universe u

namespace TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k]

local notation "𝒮" => homogeneousSubmodule k (Fin 3 → k)
local notation "P" => Proj 𝒮
local notation "f" => P ↘ Spec (CommRingCat.of k)
local notation "basis" => Pi.basisFun k (Fin 3)
local notation "degree" => Module.Basis.picardTwistEquiv (Pi.basisFun k (Fin 3))
local notation "K" => LineBundleClass.mk (Scheme.canonicalBundle k P 2)

/-- The structure sheaf of the projective plane has Euler characteristic one. -/
theorem LineBundleClass.eulerCharBelow_one_projectivePlane :
    eulerCharBelow k (1 : LineBundleClass P) 3 = 1 := by
  have h := two_mul_eulerCharBelow_projectivePlane k (1 : LineBundleClass P)
  rw [ofMul_one, map_zero] at h
  omega

local instance planeIntegral : IsIntegral P := by
  let := Proj.isIntegral_of_isDomain _ (Proj.polynomial_irrelevant_ne_bot k (Fin 3))
  exact IsIntegral.of_isIso (basis).polynomialProjIso.hom

local instance planeRegular : IsRegular P :=
  let := SmoothOfRelativeDimension.smooth 2 f
  IsRegular.of_smooth f

/-- In the hyperplane coordinate, the integral intersection pairing of the projective plane
is perfect. -/
theorem Chow.isPerfPair_classIntersectionForm_projectivePlane :
    let hP : topologicalKrullDim P = 2 := topologicalKrullDim_eq_of_smoothOfRelativeDimension f
    (classIntersectionForm k hP.le).IsPerfPair := by
  intro hP
  let e : Additive (LineBundleClass P) ≃ₗ[ℤ] (Fin 1 → ℤ) :=
    (degree).toIntLinearEquiv.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm
  let D : LinearMap.BilinForm ℤ (Fin 1 → ℤ) := dotProductBilin ℤ ℤ
  have : D.IsPerfPair := inferInstanceAs (dotProductBilin ℤ ℤ).IsPerfPair
  refine LinearMap.IsPerfPair.congr D e e _ (LinearMap.ext₂ fun x y ↦ ?_)
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, D,
    dotProductBilin_apply_apply, dotProduct, Fin.sum_univ_one, classIntersectionForm_apply]
  rw [classIntersectionNumber_projectivePlane (by simp)]
  simp [e, LinearEquiv.funUnique_apply]

/-- The projective-plane Riemann–Roch formula, multiplied by two to retain the parity
of the intersection numerator. -/
theorem LineBundleClass.eulerCharBelow_eq_riemannRoch_projectivePlane
    (a : LineBundleClass P) :
    2 * (eulerCharBelow k a 3 - 1) =
      Chow.classIntersectionNumber k P a a - Chow.classIntersectionNumber k P a K := by
  rw [mul_sub, two_mul_eulerCharBelow_projectivePlane,
    Chow.classIntersectionNumber_projectivePlane (by simp),
    Chow.classIntersectionNumber_projectivePlane (by simp), mk_canonicalBundle_projectivePlane]
  let d := degree (Additive.ofMul a)
  change (d + 1) * (d + 2) - 2 * 1 = d * d - d * degree (Additive.ofMul _)
  erw [TauCeti.SymmetricAlgebra.picardTwistEquiv_mk_twistingSheaf
      (k := k) (V := Fin 3 → k) (by simp)]
  ring

end TauCeti.AlgebraicGeometry
