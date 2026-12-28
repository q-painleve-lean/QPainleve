/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.Node.Period.Basic
public import QPainleve.AlgebraicGeometry.Curves.Node.Reindex

/-!
# Pullback of periods on numbered nodal cycles

The orientation character of the induced dihedral element is the exponent in the
period pullback formula. This applies to a self-node and to a pair of parallel nodes.
-/

public section

open AlgebraicGeometry CategoryTheory DihedralGroup TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme (NodalCycleNumbering)

universe u v w

namespace CategoryTheory.Iso

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [PrestableFamily (X ↘ Spec (.of k))] [PrestableFamily (Y ↘ Spec (.of k))]
  {ι : Type v} {p : ι → (X ↘ Spec (.of k)).smoothLocus}
  {ι' : Type w} {q : ι' → (Y ↘ Spec (.of k)).smoothLocus} {n : ℕ} [NeZero n]
  (f : X ≅ Y) [f.hom.IsOver (Spec (.of k))]
  (C : NodalCycleNumbering p n) (D : NodalCycleNumbering q n)

/-- Pullback raises the period to the orientation sign of the induced action on
the numbered boundary cycle. -/
theorem nodalPicardCycleMulEquiv_pullback_boundaryCycleAction
    (a : Y.nodalPicardKernel k) :
    Scheme.nodalPicardCycleMulEquiv C.endpoint_eq
      (f.nodalPicardKernelPullback a) =
      (Scheme.nodalPicardCycleMulEquiv D.endpoint_eq a) ^
        (cycleOrientationSign (f.boundaryCycleAction C D) : ℤ) := by
  let η := cycleOrientationSign (f.boundaryCycleAction C D)
  have horder := f.branchOrder_boundaryCycleAction C D
  rcases Int.units_eq_one_or η with h | h
  · have hne : (1 : ℤˣ) ≠ -1 := by decide
    have hη : cycleOrientationSign (f.boundaryCycleAction C D) = 1 := h
    rw [hη, Units.val_one, zpow_one]
    exact f.nodalPicardCycleMulEquiv_pullback C.endpoint_eq D.endpoint_eq false
      (by simpa only [hη, hne, Bool.false_eq_true, ↓reduceIte] using horder) a
  · have hη : cycleOrientationSign (f.boundaryCycleAction C D) = -1 := h
    rw [hη, Units.val_neg, Units.val_one, zpow_neg_one]
    exact f.nodalPicardCycleMulEquiv_pullback C.endpoint_eq D.endpoint_eq true
      (by simpa only [hη, ite_true] using horder) a

end CategoryTheory.Iso

namespace AlgebraicGeometry.Scheme.NodalCycleNumbering

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [PrestableFamily (X ↘ Spec (.of k))]
  {ι : Type v} {p : ι → (X ↘ Spec (.of k)).smoothLocus} {n : ℕ} [NeZero n]

variable (C : NodalCycleNumbering p n)

local instance : (Iso.refl X).hom.IsOver (Spec (.of k)) := by
  rw [Iso.refl_hom]
  infer_instance

/-- A change of numbering affects the gluing product only by its orientation sign. -/
@[simp] theorem nodalPicardCycleMulEquiv_reindex (g : DihedralGroup n)
    (a : X.nodalPicardKernel k) :
    X.nodalPicardCycleMulEquiv (C.reindex g).endpoint_eq a =
      X.nodalPicardCycleMulEquiv C.endpoint_eq a ^ (cycleOrientationSign g : ℤ) := by
  simpa only [Iso.nodalPicardKernelPullback_refl, boundaryCycleAction_refl_reindex] using
    (Iso.refl X).nodalPicardCycleMulEquiv_pullback_boundaryCycleAction (C.reindex g) C a

/-- Changing the initial component preserves the Picard period. -/
@[simp] theorem nodalPicardCycleMulEquiv_rotate (j : ZMod n) (a : X.nodalPicardKernel k) :
    X.nodalPicardCycleMulEquiv (C.rotate j).endpoint_eq a =
      X.nodalPicardCycleMulEquiv C.endpoint_eq a := by
  simpa only [reindex_r, cycleOrientationSign_r, Units.val_one, zpow_one] using
    C.nodalPicardCycleMulEquiv_reindex (.r j) a

/-- Reversing the orientation inverts the Picard period, also at a self-node. -/
@[simp] theorem nodalPicardCycleMulEquiv_reverse (a : X.nodalPicardKernel k) :
    X.nodalPicardCycleMulEquiv C.reverse.endpoint_eq a =
      (X.nodalPicardCycleMulEquiv C.endpoint_eq a)⁻¹ := by
  have hr : C.reindex (.sr 0) = C.reverse := by
    ext j b
    simp
  simpa only [hr, cycleOrientationSign_sr, Units.val_neg, Units.val_one, zpow_neg_one] using
    C.nodalPicardCycleMulEquiv_reindex (.sr 0) a

end AlgebraicGeometry.Scheme.NodalCycleNumbering
