/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Product
public import QPainleve.CategoryTheory.GradedObject.Monoidal

/-! # Action of a strongly graded algebra on subobjects -/

public section

open CategoryTheory MonoidalCategory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Action

variable {Y : Scheme.{u}}

section

variable {D : Type} [AddMonoid D] [DecidableEq D]
    (F : Discrete D ⥤ Y.Modules) [F.Monoidal] (W : Mod Y.Modules F.totalMon.X)

/-- The degree-zero weight acts trivially on subobjects. -/
@[simp] theorem actionImage_zero (U : Subobject W.X) :
    actionImage W (F.ιTotalMon 0) U = U := by
  refine (actionImage_congr W (j := MonObj.one (X := F.totalMon.X)) ?_ U).trans
    (actionImage_one W U)
  rw [Functor.totalMon_one, imageSubobject_comp_eq_of_epi]

/-- Multiplying weights composes the two corresponding subobject actions. -/
theorem actionImage_add (m n : D) (U : Subobject W.X) :
    actionImage W (F.ιTotalMon (m + n)) U =
      actionImage W (F.ιTotalMon m) (actionImage W (F.ιTotalMon n) U) := by
  rw [← actionImage_mul, Functor.ιTotalMon_tensorHom_ιTotalMon_mul]
  exact actionImage_congr W (imageSubobject_comp_eq_of_epi _ _).symm U

end

variable {D : Type} [AddGroup D] [DecidableEq D]
    (F : Discrete D ⥤ Y.Modules) [F.Monoidal] (W : Mod Y.Modules F.totalMon.X)

/-- A weight fixing a step may be added any integral number of times
without changing its translate. This also covers negative powers. -/
theorem actionImage_add_zsmul {n : D} {U : Subobject W.X}
    (h : actionImage W (F.ιTotalMon n) U = U) (m : D) (k : ℤ) :
    actionImage W (F.ιTotalMon (m + k • n)) U = actionImage W (F.ιTotalMon m) U := by
  have step (i : ℤ) : actionImage W (F.ιTotalMon (m + (i + 1) • n)) U =
      actionImage W (F.ιTotalMon (m + i • n)) U := by
    rw [add_zsmul, one_zsmul, ← add_assoc, actionImage_add F W _ n, h]
  induction k using Int.inductionOn' (b := 0) with
  | zero => rw [zero_zsmul, add_zero]
  | succ k _ ih => exact (step k).trans ih
  | pred k _ ih =>
    rw [← step, sub_add_cancel]
    exact ih

end AlgebraicGeometry.Scheme.Modules.Filtration.Action
