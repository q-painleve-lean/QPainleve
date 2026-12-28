/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.SurfacePair.Classes
public import TauCeti.Algebra.Module.Primitive.Basic

import QPainleve.AlgebraicGeometry.Chow.Nef.Boundary
import QPainleve.LinearAlgebra.BilinearForm.Primitive
import QPainleve.SignedClusterModularGroup.Boundary.Intersection

/-!
# Numerical tests for marked boundaries

For a marked surface, nefness of the reduced boundary is tested by pairing
its total class with each numbered component. When the Picard pairing is
perfect, primitivity, nefness and square zero can all be tested on
representatives in a bilinear presentation of an ambient lattice.
This lets the Picard lattice be the orthogonal complement of contracted
exceptional classes and lets the intersection computations use divisor
coefficients before quotienting by linear equivalence.
-/

public section

open AlgebraicGeometry CategoryTheory
open Scheme Scheme.IdealSheafData TauCeti TauCeti.AlgebraicGeometry

namespace QPainleve.MarkedPair

universe u v

section

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} [NeZero n] {L : Type v}
  [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
  (M : MarkedPair k n B)

/-- The Gram matrix of a marked nef square-zero cycle is the negative cycle Laplacian.
The two nodes of a two-component boundary contribute separately. -/
theorem intersectionForm_boundaryClass
    (hnef : M.boundaryLineBundleClass.IsNef k (M.surface ↘ Spec (.of k)))
    (hsq : Chow.classIntersectionNumber k M.surface
      M.boundaryLineBundleClass M.boundaryLineBundleClass = 0)
    (i j : ZMod n) :
    B (M.boundaryClass i) (M.boundaryClass j) =
      (-2 : ℤ) * (if i = j then 1 else 0) +
        (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0) := by
  rw [← M.intersectionBilinForm_picardMarking, M.picardMarking_boundaryClass,
    M.picardMarking_boundaryClass, ← M.boundaryPrimeEmbedding_imageCycle,
    ← M.boundaryPrimeEmbedding_imageCycle]
  exact M.imageCycle.intersectionBilinForm_numberedPrime M.isEffectiveCartier_boundaryIdeal
    hnef hsq i j

end

variable {k : Type u} [Field k] [IsSepClosed k] {n : ℕ} [NeZero n]
  {L : Type v} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
  (M : MarkedPair k n B)

local notation "S" => Spec (CommRingCat.of k)
local notation "δ" => M.boundaryLineBundleClass
local notation "d" => M.boundaryClass

/-- The total class of a marked boundary is nef exactly when it pairs
nonnegatively with every numbered component in the Picard marking. -/
theorem isNef_iff_nonneg_boundaryClass :
    LineBundleClass.IsNef k (M.surface ↘ S) δ ↔ ∀ j, 0 ≤ B (∑ i, d i) (d j) := by
  have hpair (j : ZMod n) : B (∑ i, d i) (d j) = Chow.classIntersectionNumber k M.surface δ
      (LineBundleClass.primeDivisorClass (M.boundaryPrime j)) := by
    rw [← M.classIntersectionNumber_picardMarking, M.picardMarking_sum_boundaryClass,
      M.picardMarking_boundaryClass, toMul_ofMul, toMul_ofMul]
  rw [M.isEffectiveCartier_boundaryIdeal.isNef_inv_mk_toInvertibleSheaf_iff
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (M.surface ↘ S) (n := 2))]
  simp only [← M.mem_range_boundaryPrime_iff, Set.forall_mem_range, hpair]

/-- The total boundary is nef and square zero precisely when its marked sum pairs
nonnegatively with every component and has square zero. -/
theorem nef_square_zero_iff :
    (LineBundleClass.IsNef k (M.surface ↘ S) δ ∧
      Chow.classIntersectionNumber k M.surface δ δ = 0) ↔
    (∀ j, 0 ≤ B (∑ i, d i) (d j)) ∧ B (∑ j, d j) (∑ j, d j) = 0 := by
  have hsq := M.classIntersectionNumber_picardMarking (∑ j, d j) (∑ j, d j)
  rw [M.picardMarking_sum_boundaryClass, toMul_ofMul] at hsq
  rw [M.isNef_iff_nonneg_boundaryClass, hsq]

/-- A nef boundary of square zero is orthogonal to all its components in the marking. -/
theorem sum_boundaryClass_mem_orthogonal
    (hnef : LineBundleClass.IsNef k (M.surface ↘ S) δ)
    (hsq : Chow.classIntersectionNumber k M.surface δ δ = 0) :
    (∑ j, d j) ∈ B.orthogonal (Submodule.span ℤ (Set.range d)) := by
  rw [← M.picardMarking_mem_boundaryOrthogonal_iff, M.picardMarking_sum_boundaryClass]
  have h := M.isEffectiveCartier_boundaryIdeal
  exact (h.effectiveCartierClass_mem_boundaryOrthogonal_iff_of_isNef hnef).mpr hsq

/-- The total reduced boundary is primitive, nef and square zero exactly when
the sum of the numbered classes satisfies the corresponding Picard lattice tests. -/
theorem primitive_nef_square_zero_iff :
    (IsPrimitive (Additive.ofMul δ) ∧ LineBundleClass.IsNef k (M.surface ↘ S) δ ∧
      Chow.classIntersectionNumber k M.surface δ δ = 0) ↔
    IsPrimitive (∑ j, d j) ∧ (∀ j, 0 ≤ B (∑ i, d i) (d j)) ∧
      B (∑ j, d j) (∑ j, d j) = 0 := by
  rw [M.nef_square_zero_iff, ← M.picardMarking_sum_boundaryClass, M.picardMarking.isPrimitive_iff]

/-- Equal numbered classes in a common Picard marking transport primitivity,
nefness and square zero of the total reduced boundary class. -/
theorem primitive_nef_square_zero_iff_of_boundaryClass_eq
    (M : MarkedPair k n B) (N : MarkedPair k n B)
    (hclass : ∀ j, M.boundaryClass j = N.boundaryClass j) :
    (TauCeti.IsPrimitive (Additive.ofMul M.boundaryLineBundleClass) ∧
      LineBundleClass.IsNef k (M.surface ↘ S) M.boundaryLineBundleClass ∧
      Chow.classIntersectionNumber k M.surface
        M.boundaryLineBundleClass M.boundaryLineBundleClass = 0) ↔
    (TauCeti.IsPrimitive (Additive.ofMul N.boundaryLineBundleClass) ∧
      LineBundleClass.IsNef k (N.surface ↘ S) N.boundaryLineBundleClass ∧
      Chow.classIntersectionNumber k N.surface
        N.boundaryLineBundleClass N.boundaryLineBundleClass = 0) := by
  rw [M.primitive_nef_square_zero_iff, N.primitive_nef_square_zero_iff, funext hclass]

/-- Given an isometry into an ambient bilinear space and a surjective
bilinear presentation of that space, the target conditions for the reduced
boundary can be checked on any lifts of its numbered components. The pairing
to one uses an arbitrary vector in the presenting module. -/
theorem primitive_nef_square_zero_iff_of_isometry
    [B.IsPerfPair] {A V : Type*} [AddCommGroup A] [AddCommGroup V]
    {C : LinearMap.BilinForm ℤ A} {F : LinearMap.BilinForm ℤ V}
    (e : B →bᵢ C) (q : F →bᵢ C) (hq : Function.Surjective q)
    (a : ZMod n → V) (ha : ∀ j, q (a j) = e (d j)) :
    (IsPrimitive (Additive.ofMul δ) ∧ LineBundleClass.IsNef k (M.surface ↘ S) δ ∧
      Chow.classIntersectionNumber k M.surface δ δ = 0) ↔
    (∃ x, F (∑ j, a j) x = 1) ∧ (∀ j, 0 ≤ F (∑ i, a i) (a j)) ∧
      F (∑ j, a j) (∑ j, a j) = 0 := by
  have hsum : q (∑ j, a j) = e (∑ j, d j) := by
    simp only [map_sum, ha]
  have hprim : IsPrimitive (∑ j, d j) ↔ ∃ x, F (∑ j, a j) x = 1 := by
    rw [e.isPrimitive_iff_exists_apply_eq_one (LinearMap.IsPerfPair.bijective_right B).surjective,
      ← hsum]
    simpa only [q.map_app] using (hq.exists (p := fun y ↦ C (q (∑ j, a j)) y = 1))
  have hnef (j : ZMod n) : F (∑ i, a i) (a j) = B (∑ i, d i) (d j) := by
    rw [← q.map_app, hsum, ha, e.map_app]
  have hsq : F (∑ j, a j) (∑ j, a j) = B (∑ j, d j) (∑ j, d j) := by
    rw [← q.map_app, hsum, e.map_app]
  rw [M.primitive_nef_square_zero_iff, hprim]
  simp only [hnef, hsq]

end QPainleve.MarkedPair
