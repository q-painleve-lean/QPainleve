/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Chow.SurfaceIntersection
public import QPainleve.AlgebraicGeometry.SurfacePair.Numbered
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
import QPainleve.LinearAlgebra.BilinearForm.Isometry

/-!
# Picard markings of numbered surface pairs
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u v

namespace QPainleve

variable (k : Type u) [Field k] [IsSepClosed k] (n : ℕ) [NeZero n]
  {L : Type v} [AddCommGroup L] (B : LinearMap.BilinForm ℤ L)

local notation "S" => Spec (CommRingCat.of k)

open SurfacePair

/-- A numbered pair with a fixed isometry from the integral lattice to its Picard group. -/
structure MarkedPair extends NumberedSurfacePair k n where
  /-- The marking identifies the fixed integral form with the surface intersection pairing. -/
  marking :
    letI : SmoothOfRelativeDimension 2 (toNumberedSurfacePair.surface ↘ S) := smooth
    B.IsometryEquiv (Chow.intersectionBilinForm k toNumberedSurfacePair.surface)

namespace MarkedPair

variable {k n B} (M : MarkedPair k n B)

/-- Reverse the boundary orientation while retaining the same Picard marking. -/
@[expose, simps toNumberedSurfacePair marking]
def reverse : MarkedPair k n B := ⟨M.toNumberedSurfacePair.reverse, M.marking⟩

@[simp] theorem reverse_reverse : M.reverse.reverse = M :=
  congrArg (fun c ↦ { M with cycle := c }) M.cycle.reverse_reverse

/-- The underlying Picard marking, with tensor product written additively. -/
def picardMarking : L ≃ₗ[ℤ] Additive (LineBundleClass M.surface) :=
  M.marking.toLinearEquiv

@[simp] theorem reverse_picardMarking : M.reverse.picardMarking = M.picardMarking := (rfl)

/-- The underlying Picard marking evaluates to the same class as the intersection marking. -/
theorem picardMarking_apply (a : L) :
    M.picardMarking a = M.marking a :=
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

end MarkedPair

end QPainleve
