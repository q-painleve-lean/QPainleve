/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.SurfacePair.RationalSurface
public import QPainleve.SignedClusterModularGroup.Boundary.Isometry

import QPainleve.SignedClusterModularGroup.Boundary.Intersection

/-!
# Reversing involutions of marked anticanonical cycles

The actual numbered components and nodes of a nef square-zero boundary give the
negative cycle Laplacian in the Picard marking. For a primitive anticanonical
boundary on a rational surface, the marked lattice then contains an involution
with negative sign. Its actions on the boundary and its orthogonal complement
are supplied by `SignedBoundaryIsometryGroup.nonempty_cycleReversingInvolution`.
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
local notation "classOf(" h ")" => (LineBundleClass.mk (IsEffectiveCartier.toInvertibleSheaf h))⁻¹
local notation "K" => LineBundleClass.mk (Scheme.canonicalBundle k M.surface 2)

variable [Scheme.IsRationalOver (M.surface ↘ Spec (CommRingCat.of k))]

local notation "d[" h "]" => M.boundaryClass h
local notation "δ[" h "]" => ∑ j, d[h] j

open SignedBoundaryIsometryGroup

local notation "cartier" => M.isEffectiveCartier_boundaryIdeal

/-- A primitive nef square-zero anticanonical cycle on a marked rational surface admits a
signed Picard involution that reflects the numbered components about a component. It fixes the
total cycle and a square `-1` class meeting that component once. On the orthogonal complement
the involution is negation corrected in the direction of the total cycle. -/
theorem nonempty_cycleReversingInvolution
    (hcan : classOf(cartier) = K⁻¹) (hnef : (classOf(cartier)).IsNef k f)
    (hsq : Chow.classIntersectionNumber k M.surface classOf(cartier) classOf(cartier) = 0)
    (hprim : IsPrimitive (Additive.ofMul classOf(cartier))) :
    Nonempty (CycleReversingInvolution B d[cartier]) := by
  let hD := cartier
  let : B.IsPerfPair := M.isPerfPair_of_isRationalOver
  let : Module.Free ℤ (Additive (LineBundleClass M.surface)) :=
    M.surface.free_picard_of_isRationalOver k
  let : Module.Finite ℤ (Additive (LineBundleClass M.surface)) :=
    M.surface.finite_picard_of_isRationalOver k
  let : Module.Free ℤ L := Module.Free.of_equiv M.picardMarking.symm
  let : Module.Finite ℤ L := Module.Finite.of_surjective _ M.picardMarking.symm.surjective
  have hprimitive : IsPrimitive (δ[hD]) :=
    M.picardMarking.isPrimitive_iff.mp (by rwa [M.picardMarking_sum_boundaryClass])
  exact SignedBoundaryIsometryGroup.nonempty_cycleReversingInvolution B d[hD] M.isSymm
    (M.intersectionForm_boundaryClass hD hnef hsq) hprimitive
    (M.isCharacteristic_sum_boundaryClass hD hcan)

end QPainleve.MarkedPair
