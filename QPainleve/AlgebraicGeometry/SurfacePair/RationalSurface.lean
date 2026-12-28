/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Basic
public import QPainleve.AlgebraicGeometry.SurfacePair.Classes

import QPainleve.LinearAlgebra.BilinearForm.Isometry

/-!
# Marked rational surfaces

The Picard marking transfers perfectness and the characteristic property
of the canonical class to the marked lattice.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry LineBundleClass
open Scheme Scheme.IdealSheafData LinearMap

universe u

namespace QPainleve.MarkedPair

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} [NeZero n] {L : Type u}
  [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
  (M : MarkedPair k n B)

local notation "S" => Spec (CommRingCat.of k)
local notation "f" => (M.surface ↘ S)
local notation "D" => M.boundaryIdeal
local notation "classOf(" h ")" => (LineBundleClass.mk (IsEffectiveCartier.toInvertibleSheaf h))⁻¹
local notation "K" => LineBundleClass.mk (Scheme.canonicalBundle k M.surface 2)

variable [Scheme.IsRationalOver (M.surface ↘ Spec (CommRingCat.of k))]

local notation "d[" h "]" => M.boundaryClass h
local notation "δ[" h "]" => ∑ j, d[h] j

include M in
/-- The Picard marking of a rational surface gives a perfect pairing. -/
theorem isPerfPair_of_isRationalOver : B.IsPerfPair :=
  M.marking.isPerfPair_iff.mpr (Chow.isPerfPair_intersectionBilinForm_of_isRationalOver k M.surface)

/-- The sum of the marked anticanonical cycle classes is characteristic. -/
theorem isCharacteristic_sum_boundaryClass (hD : (D).IsEffectiveCartier)
    (hcan : classOf(hD) = K⁻¹) :
    B.IsCharacteristic (δ[hD]) := by
  let : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have hform : Chow.intersectionBilinForm k M.surface = Chow.classIntersectionForm k
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension f (n := 2)).le := by
    ext x y
    simp only [Chow.intersectionBilinForm_apply, Chow.classIntersectionForm_apply]
  have hchar := Chow.isCharacteristic_canonicalBundle_of_isRationalOver k M.surface
  have hneg := BilinForm.isCharacteristic_neg_iff.mpr hchar
  apply M.marking.isCharacteristic_apply_iff.mp
  have hsum : M.marking (δ[hD]) = -Additive.ofMul K := by
    rw [← M.picardMarking_apply, M.picardMarking_sum_boundaryClass, hcan, ofMul_inv]
  exact hsum.symm ▸ hform.symm ▸ hneg

end QPainleve.MarkedPair
