/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Basic
public import QPainleve.AlgebraicGeometry.Chow.SurfaceIntersection
public import QPainleve.AlgebraicGeometry.LogCalabiYau.CyclePair

import QPainleve.AlgebraicGeometry.LogCalabiYau.Period.Isometry
import QPainleve.LinearAlgebra.BilinearForm.Isometry

/-!
# Picard markings of numbered surface pairs

A `MarkedPair` equips a `NumberedSurfacePair` with a fixed isometry from an integral lattice to
its Picard intersection form. The marking transports the numbered boundary prime classes and the
boundary orthogonal complement into the fixed lattice.

## Main declarations

* `QPainleve.MarkedPair`: a `NumberedSurfacePair` with a fixed Picard lattice isometry `marking`,
  dihedral reindexing (`reverse`, `rotate`, `reindex`), and `toCyclePair`.
* `QPainleve.MarkedPair.picardMarking`: underlying `ℤ`-linear equivalence `L ≃ₗ[ℤ] Pic(Y)`.
* `QPainleve.MarkedPair.boundaryClass`: numbered boundary prime divisor classes in the lattice `L`.
* `QPainleve.MarkedPair.boundaryOrthogonalMarking`: transports the orthogonal complement of the
  marked boundary classes in `L` to `D^⊥ ⊆ Pic(Y)`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory DihedralGroup Order TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData LinearMap

universe u v w

namespace QPainleve

variable (k : Type u) [Field k] [IsSepClosed k] (n : ℕ) [NeZero n]
  {L : Type v} [AddCommGroup L] (B : LinearMap.BilinForm ℤ L)

local notation "S" => Spec (CommRingCat.of k)

open SurfacePair

/-- A numbered pair with a fixed isometry from the integral lattice to its Picard group. -/
structure MarkedPair extends NumberedSurfacePair k n where
  /-- The marking identifies the fixed integral form with the surface intersection pairing. -/
  marking : B.IsometryEquiv (Chow.intersectionBilinForm k toSurfacePair.surface)

namespace MarkedPair

variable {k n B} (M : MarkedPair k n B)

/-- Reverse the boundary orientation while retaining the same Picard marking. -/
@[expose, simps toNumberedSurfacePair marking]
def reverse : MarkedPair k n B := ⟨M.toNumberedSurfacePair.reverse, M.marking⟩

@[simp]
theorem reverse_reverse : M.reverse.reverse = M :=
  congrArg (fun c ↦ { M with cycle := c }) M.cycle.reverse_reverse

/-- Start the marked boundary cycle at component `a`, retaining the same Picard marking. -/
@[expose, simps toNumberedSurfacePair marking]
def rotate (a : ZMod n) : MarkedPair k n B := ⟨M.toNumberedSurfacePair.rotate a, M.marking⟩

/-- Reindex the marked boundary cycle by `g : DihedralGroup n`, retaining the Picard marking. -/
@[expose, simps toNumberedSurfacePair marking]
def reindex (g : DihedralGroup n) : MarkedPair k n B :=
  ⟨M.toNumberedSurfacePair.reindex g, M.marking⟩

@[simp]
theorem reindex_r (a : ZMod n) : M.reindex (.r a) = M.rotate a :=
  congrArg (fun c ↦ { M with cycle := c }) (M.cycle.reindex_r a)

@[simp]
theorem reindex_sr (a : ZMod n) : M.reindex (.sr a) = (M.rotate (-a)).reverse :=
  congrArg (fun c ↦ { M with cycle := c }) (M.cycle.reindex_sr a)

@[simp]
theorem reindex_one : M.reindex 1 = M :=
  congrArg (fun c ↦ { M with cycle := c }) M.cycle.reindex_one

/-- Reindexing twice composes the dihedral group elements. -/
theorem reindex_reindex (g h : DihedralGroup n) :
    (M.reindex g).reindex h = M.reindex (g * h) :=
  congrArg (fun c ↦ { M with cycle := c }) (M.cycle.reindex_reindex g h)

@[simp]
theorem rotate_zero : M.rotate 0 = M := by
  simpa only [← reindex_r, ← DihedralGroup.one_def] using M.reindex_one

/-- Rotating twice adds the shift parameters. -/
theorem rotate_rotate (a b : ZMod n) : (M.rotate a).rotate b = M.rotate (a + b) := by
  simpa only [← reindex_r, DihedralGroup.r_mul_r] using M.reindex_reindex (.r a) (.r b)

/-- Reversing a marked pair is the dihedral reindexing by `sr 0`. -/
theorem reverse_eq_reindex : M.reverse = M.reindex (.sr 0) := by
  rw [reindex_sr, neg_zero, rotate_zero]

instance [h : Scheme.IsRationalOver (M.surface ↘ S)] :
    Scheme.IsRationalOver (M.reverse.surface ↘ S) := h

instance [h : Scheme.IsRationalOver (M.surface ↘ S)] (a : ZMod n) :
    Scheme.IsRationalOver ((M.rotate a).surface ↘ S) := h

instance [h : Scheme.IsRationalOver (M.surface ↘ S)] (g : DihedralGroup n) :
    Scheme.IsRationalOver ((M.reindex g).surface ↘ S) := h

/-- Package a marked rational surface pair with anticanonical boundary as a `CyclePair`. -/
abbrev toCyclePair [Scheme.IsRationalOver (M.surface ↘ S)]
    (hcan : LineBundleClass.mk M.isEffectiveCartier_boundaryIdeal.toInvertibleSheaf =
      LineBundleClass.mk (Scheme.canonicalBundle k M.surface 2)) : CyclePair k n where
  toNumberedSurfacePair := M.toNumberedSurfacePair
  anticanonical := hcan

@[simp]
theorem toCyclePair_reverse [Scheme.IsRationalOver (M.surface ↘ S)]
    (hcan : LineBundleClass.mk M.isEffectiveCartier_boundaryIdeal.toInvertibleSheaf =
      LineBundleClass.mk (Scheme.canonicalBundle k M.surface 2)) :
    M.reverse.toCyclePair hcan = (M.toCyclePair hcan).reverse :=
  (rfl)

@[simp]
theorem toCyclePair_rotate [Scheme.IsRationalOver (M.surface ↘ S)]
    (hcan : LineBundleClass.mk M.isEffectiveCartier_boundaryIdeal.toInvertibleSheaf =
      LineBundleClass.mk (Scheme.canonicalBundle k M.surface 2)) (a : ZMod n) :
    (M.rotate a).toCyclePair hcan = (M.toCyclePair hcan).rotate a :=
  (rfl)

@[simp]
theorem toCyclePair_reindex [Scheme.IsRationalOver (M.surface ↘ S)]
    (hcan : LineBundleClass.mk M.isEffectiveCartier_boundaryIdeal.toInvertibleSheaf =
      LineBundleClass.mk (Scheme.canonicalBundle k M.surface 2)) (g : DihedralGroup n) :
    (M.reindex g).toCyclePair hcan = (M.toCyclePair hcan).reindex g :=
  (rfl)

/-- The underlying Picard marking, with tensor product written additively. -/
def picardMarking : L ≃ₗ[ℤ] Additive (LineBundleClass M.surface) :=
  M.marking.toLinearEquiv

@[simp]
theorem reverse_picardMarking : M.reverse.picardMarking = M.picardMarking := (rfl)

@[simp]
theorem rotate_picardMarking (a : ZMod n) : (M.rotate a).picardMarking = M.picardMarking := (rfl)

@[simp]
theorem reindex_picardMarking (g : DihedralGroup n) :
    (M.reindex g).picardMarking = M.picardMarking := (rfl)

/-- The underlying Picard marking evaluates to the same class as the intersection marking. -/
theorem picardMarking_apply (a : L) :
    M.picardMarking a = M.marking a := (rfl)

@[simp]
theorem picardMarking_mk {X : Scheme.{u}} [X.Over S] [IsIntegral X] [X.IsProjectiveOver k]
    [SmoothOfRelativeDimension 2 (X ↘ S)] (D : X.IdealSheafData)
    [PrestableFamily (D.subscheme ↘ S)]
    (A : Scheme.NodalCycleNumbering (k := k) (X := D.subscheme)
      (Empty.elim : Empty → (D.subscheme ↘ S).smoothLocus) n)
    (μ : B.IsometryEquiv (Chow.intersectionBilinForm k X)) (x : L) :
    (MarkedPair.mk (NumberedSurfacePair.mk (SurfacePair.mk (k := k) X D) A) μ).picardMarking x =
      μ x :=
  (rfl)

/-- The Picard marking sends the fixed form to the intersection form on the surface. -/
@[simp high]
theorem intersectionBilinForm_picardMarking (x y : L) :
    Chow.intersectionBilinForm k M.surface (M.picardMarking x) (M.picardMarking y) = B x y :=
  M.marking.map_app y x

/-- The intersection number of two marked classes is their lattice pairing. -/
@[simp]
theorem classIntersectionNumber_picardMarking (x y : L) :
    Chow.classIntersectionNumber k M.surface (M.picardMarking x).toMul
      (M.picardMarking y).toMul = B x y :=
  (Chow.intersectionBilinForm_apply k M.surface _ _).symm.trans
    (M.intersectionBilinForm_picardMarking x y)

include M in
/-- The form of a marked pair is symmetric. -/
theorem isSymm : B.IsSymm :=
  M.marking.isSymm_iff.mp (Chow.isSymm_intersectionBilinForm k M.surface)

/-- A perfect pairing on the marked lattice gives a perfect Picard intersection pairing. -/
theorem isPerfPair_intersectionForm [B.IsPerfPair] :
    (Chow.intersectionBilinForm k M.surface).IsPerfPair :=
  M.marking.isPerfPair_iff.mp inferInstance

/-- The class of the numbered prime divisor in the fixed Picard marking. -/
def boundaryClass (j : ZMod n) : L :=
  M.picardMarking.symm (Additive.ofMul (LineBundleClass.primeDivisorClass (M.boundaryPrime j)))

@[simp]
theorem boundaryClass_mk {X : Scheme.{u}} [X.Over S] [IsIntegral X] [X.IsProjectiveOver k]
    [SmoothOfRelativeDimension 2 (X ↘ S)] (D : X.IdealSheafData)
    [PrestableFamily (D.subscheme ↘ S)]
    (A : Scheme.NodalCycleNumbering (k := k) (X := D.subscheme)
      (Empty.elim : Empty → (D.subscheme ↘ S).smoothLocus) n)
    (μ : B.IsometryEquiv (Chow.intersectionBilinForm k X)) (j : ZMod n) :
    letI : IsNoetherian X := isNoetherian_of_finiteType (X ↘ S)
    letI := (X ↘ S).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
    (MarkedPair.mk (NumberedSurfacePair.mk (SurfacePair.mk (k := k) X D) A) μ).boundaryClass j =
      μ.symm (Additive.ofMul (LineBundleClass.primeDivisorClass
        (D.boundaryPrimeEmbedding
          (A.boundaryPrimeEquiv (D.isEffectiveCartier_of_prestable (k := k)) j)))) := by
  rw [boundaryClass, NumberedSurfacePair.boundaryPrime_mk]
  rfl

/-- The Picard marking sends the numbered boundary class to the class of its prime divisor. -/
@[simp]
theorem picardMarking_boundaryClass (j : ZMod n) :
    M.picardMarking (M.boundaryClass j) =
      Additive.ofMul (LineBundleClass.primeDivisorClass (M.boundaryPrime j)) := by
  simp [boundaryClass]

/-- Reversal reindexes the marked classes by the same reflection as the primes. -/
@[simp]
theorem reverse_boundaryClass (j : ZMod n) :
    M.reverse.boundaryClass j = M.boundaryClass (-j) := by
  rw [boundaryClass, reverse_picardMarking]
  exact congrArg (fun q ↦ M.picardMarking.symm (Additive.ofMul
    (LineBundleClass.primeDivisorClass q))) (M.toNumberedSurfacePair.reverse_boundaryPrime j)

/-- Rotation shifts the marked boundary classes by `a`. -/
@[simp]
theorem rotate_boundaryClass (a j : ZMod n) :
    (M.rotate a).boundaryClass j = M.boundaryClass (j + a) := by
  rw [boundaryClass, rotate_picardMarking]
  exact congrArg (fun q ↦ M.picardMarking.symm (Additive.ofMul
    (LineBundleClass.primeDivisorClass q))) (M.toNumberedSurfacePair.rotate_boundaryPrime a j)

/-- Reindexing permutes the marked boundary classes by the vertex action of `g`. -/
@[simp]
theorem reindex_boundaryClass (g : DihedralGroup n) (j : ZMod n) :
    (M.reindex g).boundaryClass j = M.boundaryClass (cycleVertexPerm g j) := by
  rw [boundaryClass, reindex_picardMarking]
  exact congrArg (fun q ↦ M.picardMarking.symm (Additive.ofMul
    (LineBundleClass.primeDivisorClass q))) (M.toNumberedSurfacePair.reindex_boundaryPrime g j)

/-- A marked Picard pullback takes each numbered boundary class to the class
at the inverse image of that component under the induced action on branches. -/
theorem picard_boundaryClass {L₁ : Type w} [AddCommGroup L₁] {B₁ : LinearMap.BilinForm ℤ L₁}
    {N : MarkedPair k n B₁} (e : M.pair ≅ N.pair) (j : ZMod n) :
    M.picardMarking.symm (Additive.ofMul (LineBundleClass.pullback (SurfacePair.surfaceIso e).hom
      (N.picardMarking (N.boundaryClass j)).toMul)) = M.boundaryClass
      (cycleVertexPerm ((SurfacePair.boundaryIso e).boundaryCycleAction M.cycle N.cycle)⁻¹ j) := by
  let g := (SurfacePair.boundaryIso e).boundaryCycleAction M.cycle N.cycle
  have hprime := M.map_boundaryPrime e (cycleVertexPerm g⁻¹ j)
  rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] at hprime
  apply M.picardMarking.injective
  rw [LinearEquiv.apply_symm_apply, N.picardMarking_boundaryClass,
    M.picardMarking_boundaryClass, toMul_ofMul]
  exact congrArg Additive.ofMul (hprime ▸
    LineBundleClass.pullback_primeDivisorClass_mapOfIsOpenImmersion
      (SurfacePair.surfaceIso e).hom (M.boundaryPrime (cycleVertexPerm g⁻¹ j)))

/-- In the Picard marking the sum of the numbered boundary classes is the
class of the reduced Cartier boundary. -/
theorem picardMarking_sum_boundaryClass :
    M.picardMarking (∑ j, M.boundaryClass j) =
      Additive.ofMul M.boundaryLineBundleClass := by
  rw [map_sum]
  simpa only [M.picardMarking_boundaryClass] using M.ofMul_boundaryLineBundleClass_eq_sum.symm

/-- The Picard marking identifies the orthogonal to the numbered boundary classes with
the geometric boundary orthogonal. -/
theorem picardMarking_mem_boundaryOrthogonal_iff (x : L) :
    M.picardMarking x ∈ M.boundaryOrthogonal ↔
      x ∈ B.orthogonal (Submodule.span ℤ (Set.range M.boundaryClass)) := by
  refine Iff.trans (M.cycle.mem_boundaryOrthogonal_iff M.isEffectiveCartier_boundaryIdeal
    (M.picardMarking x)) ?_
  simp only [← M.boundaryPrime_def, ← M.picardMarking_boundaryClass,
    M.intersectionBilinForm_picardMarking, LinearMap.BilinForm.orthogonal,
    Submodule.mem_orthogonalBilin_span, Set.forall_mem_range]

/-- The Picard marking restricts to the orthogonal of the numbered boundary classes. -/
def boundaryOrthogonalMarking {d : ZMod n → L} (hd : M.boundaryClass = d) :
    B.orthogonal (Submodule.span ℤ (Set.range d)) ≃ₗ[ℤ] M.boundaryOrthogonal :=
  M.picardMarking.ofSubmodules _ _
    (Submodule.ext fun x ↦ by
      obtain ⟨y, rfl⟩ := M.picardMarking.surjective x
      rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
        M.picardMarking_mem_boundaryOrthogonal_iff, hd])

/-- The restricted marking acts by the Picard marking on the underlying classes. -/
@[simp]
theorem coe_boundaryOrthogonalMarking_apply {d : ZMod n → L} (hd : M.boundaryClass = d)
    (x : B.orthogonal (Submodule.span ℤ (Set.range d))) :
    (M.boundaryOrthogonalMarking hd x).val = M.picardMarking x.val :=
  LinearEquiv.ofSubmodules_apply _ _ x

section RationalSurface

variable [IsAlgClosed k] [Scheme.IsRationalOver (M.surface ↘ Spec (CommRingCat.of k))]

include M in
/-- The Picard marking of a rational surface gives a perfect pairing. -/
theorem isPerfPair_of_isRationalOver : B.IsPerfPair :=
  M.marking.isPerfPair_iff.mpr (Chow.isPerfPair_intersectionBilinForm_of_isRationalOver k M.surface)

/-- The sum of the marked anticanonical cycle classes is characteristic. -/
theorem isCharacteristic_sum_boundaryClass
    (hcan : M.boundaryLineBundleClass =
      (LineBundleClass.mk (Scheme.canonicalBundle k M.surface 2))⁻¹) :
    B.IsCharacteristic (∑ j, M.boundaryClass j) := by
  have hchar := Chow.isCharacteristic_canonicalBundle_of_isRationalOver k M.surface
  have hneg := BilinForm.isCharacteristic_neg_iff.mpr hchar
  apply M.marking.isCharacteristic_apply_iff.mp
  have hsum : M.marking (∑ j, M.boundaryClass j) =
      -Additive.ofMul (LineBundleClass.mk (Scheme.canonicalBundle k M.surface 2)) := by
    rw [← M.picardMarking_apply, M.picardMarking_sum_boundaryClass, hcan, ofMul_inv]
  exact hsum.symm ▸ (Chow.intersectionBilinForm_def k M.surface).symm ▸ hneg

end RationalSurface

end MarkedPair

end QPainleve
