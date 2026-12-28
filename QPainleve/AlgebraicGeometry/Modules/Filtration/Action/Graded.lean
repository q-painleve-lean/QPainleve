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
open CategoryTheory.Functor.LaxMonoidal

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Action

variable {Y : Scheme.{u}}

section

variable {D : Type} [AddMonoid D] [DecidableEq D]
    (F : Discrete D ⥤ Y.Modules) [F.LaxMonoidal] (W : Mod Y.Modules F.totalMon.X)

/-- The degree-zero weight acts trivially on subobjects. -/
@[simp] theorem actionImage_zero [Epi (ε F)] (U : Subobject W.X) :
    actionImage W (F.ιTotalMon 0) U = U := by
  refine (actionImage_congr W (j := MonObj.one (X := F.totalMon.X)) ?_ U).trans
    (actionImage_one W U)
  rw [Functor.totalMon_one, imageSubobject_comp_eq_of_epi]

/-- Multiplying weights composes the two corresponding subobject actions. -/
theorem actionImage_add (m n : D) [Epi (μ F (.mk m) (.mk n))] (U : Subobject W.X) :
    actionImage W (F.ιTotalMon (m + n)) U =
      actionImage W (F.ιTotalMon m) (actionImage W (F.ιTotalMon n) U) := by
  rw [← actionImage_mul, Functor.ιTotalMon_tensorHom_ιTotalMon_mul]
  exact actionImage_congr W (imageSubobject_comp_eq_of_epi _ _).symm U

end

variable {D : Type} [AddGroup D] [DecidableEq D]
    (F : Discrete D ⥤ Y.Modules) [F.LaxMonoidal] (W : Mod Y.Modules F.totalMon.X)

/-- A weight fixing a step may be added any integral number of times
without changing its translate. This also covers negative powers. -/
theorem actionImage_add_zsmul [Epi (ε F)] [∀ m n : D, Epi (μ F (.mk m) (.mk n))]
    {n : D} {U : Subobject W.X}
    (h : actionImage W (F.ιTotalMon n) U = U) (m : D) (k : ℤ) :
    actionImage W (F.ιTotalMon (m + k • n)) U = actionImage W (F.ιTotalMon m) U := by
  let _ : MulAction (Multiplicative D) (Subobject W.X) := {
    smul a := actionImage W (F.ιTotalMon a.toAdd)
    one_smul := actionImage_zero F W
    mul_smul a b := actionImage_add F W a.toAdd b.toAdd }
  have hn : U ∈ MulAction.fixedBy (Subobject W.X) (Multiplicative.ofAdd n) := h
  have hk : actionImage W (F.ιTotalMon (k • n)) U = U := MulAction.mem_fixedBy_zpow hn k
  rw [actionImage_add, hk]

end AlgebraicGeometry.Scheme.Modules.Filtration.Action
