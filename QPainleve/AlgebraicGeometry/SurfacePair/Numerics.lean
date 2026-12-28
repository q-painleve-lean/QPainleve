/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.SurfacePair.Classes
public import TauCeti.Algebra.Module.Primitive.Basic

import QPainleve.AlgebraicGeometry.Chow.Boundary.Cycle
import QPainleve.AlgebraicGeometry.Chow.Isomorphism
import QPainleve.AlgebraicGeometry.Chow.Nef.Boundary
import QPainleve.LinearAlgebra.BilinearForm.Primitive
import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Pullback

/-!
# Numerical tests for marked boundaries

For a marked surface, nefness of the reduced boundary is tested by pairing
its total class with each numbered component. When pairing on the right represents every
linear functional, primitivity, nefness and square zero can all be tested on
representatives in a bilinear presentation of an ambient lattice.
This lets the Picard lattice be the orthogonal complement of contracted
exceptional classes and lets the intersection computations use divisor
coefficients before quotienting by linear equivalence.
-/

public section

open AlgebraicGeometry CategoryTheory
open Scheme Scheme.IdealSheafData TauCeti TauCeti.AlgebraicGeometry

namespace QPainleve

universe u v

variable {k : Type u} [Field k]

local notation "S" => Spec (CommRingCat.of k)

namespace SurfacePair

variable {M N : SurfacePair k}

local notation "classOf(" h ")" => (LineBundleClass.mk (IsEffectiveCartier.toInvertibleSheaf h))⁻¹

/-- A surface pair isomorphism transports a Cartier boundary with nef class of
self-intersection zero to a boundary with the same properties. -/
theorem exists_nef_square_zero_boundary_of_pairIso
    (f : M.pair ≅ N.pair) (h : M.boundaryIdeal.IsEffectiveCartier)
    (hnef : LineBundleClass.IsNef k (M.surface ↘ S) classOf(h))
    (hsq : Chow.classIntersectionNumber k M.surface classOf(h) classOf(h) = 0) :
    ∃ h' : N.boundaryIdeal.IsEffectiveCartier, LineBundleClass.IsNef k (N.surface ↘ S) classOf(h') ∧
      Chow.classIntersectionNumber k N.surface classOf(h') classOf(h') = 0 := by
  let e := surfaceIso f.symm
  let : e.hom.IsOver S := inferInstanceAs ((surfaceIso f.symm).hom.IsOver S)
  have h' : N.boundaryIdeal.IsEffectiveCartier :=
    comap_boundaryIdeal_surfaceIso f.symm ▸ h.comap (surfaceIso f.symm).hom
  have hclass : LineBundleClass.pullback e.hom classOf(h) = classOf(h') :=
    pullback_boundaryLineBundleClass f.symm h' h
  let : Smooth (M.surface ↘ S) := SmoothOfRelativeDimension.smooth 2 _
  refine ⟨h', ?_, ?_⟩
  · rw [← hclass]
    simpa only [comp_over] using hnef.pullback e.hom
  · rw [← hclass, Chow.classIntersectionNumber_pullback_of_isIso, hsq]

end SurfacePair

namespace MarkedPair

variable [IsSepClosed k] {n : ℕ} [NeZero n]
  {L : Type v} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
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

/-- The marked classes distinguish the components of a nef square-zero boundary. -/
theorem boundaryClass_injective_of_nef_square_zero (M : MarkedPair k n B)
    (hnef : LineBundleClass.IsNef k (M.surface ↘ S) M.boundaryLineBundleClass)
    (hsq : let δ := M.boundaryLineBundleClass
      Chow.classIntersectionNumber k M.surface δ δ = 0) :
    Function.Injective (M.boundaryClass) := by
  have hconn := M.isConnected_support_boundaryIdeal.isPreconnected
  intro i j hij
  have hclass := congrArg M.picardMarking hij
  rw [M.picardMarking_boundaryClass, M.picardMarking_boundaryClass] at hclass
  apply M.boundaryPrime_injective
  exact M.isEffectiveCartier_boundaryIdeal.primeDivisorClass_injOn_of_isPreconnected_of_isNef
    hconn hnef hsq
    ((M.mem_range_boundaryPrime_iff _).mp (Set.mem_range_self i))
    ((M.mem_range_boundaryPrime_iff _).mp (Set.mem_range_self j))
    (congrArg Additive.toMul hclass)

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
    (hB : Function.Surjective B.flip) {A V : Type*} [AddCommGroup A] [AddCommGroup V]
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
    rw [e.isPrimitive_iff_exists_apply_eq_one hB, ← hsum]
    simpa only [q.map_app] using (hq.exists (p := fun y ↦ C (q (∑ j, a j)) y = 1))
  have hnef (j : ZMod n) : F (∑ i, a i) (a j) = B (∑ i, d i) (d j) := by
    rw [← q.map_app, hsum, ha, e.map_app]
  have hsq : F (∑ j, a j) (∑ j, a j) = B (∑ j, d j) (∑ j, d j) := by
    rw [← q.map_app, hsum, e.map_app]
  rw [M.primitive_nef_square_zero_iff, hprim]
  simp only [hnef, hsq]

end MarkedPair

end QPainleve
