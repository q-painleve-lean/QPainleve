/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic

/-! # Restriction of scalars on Ext groups of modules -/

public section

open scoped ModuleCat.Algebra

universe u v w

namespace CategoryTheory.Abelian.Ext

variable {R : Type u} [CommRing R] [HasExt.{w} (ModuleCat.{v} R)]
  (k : Type*) [CommRing k] [Algebra k R]

/-- Restricting scalars on Ext agrees with the action coming from the
linear structure on the module category over the base. -/
theorem isScalarTower_moduleCat {N M : ModuleCat.{v} R} (n : ℕ) :
    IsScalarTower k R (Ext.{w} N M n) := by
  refine IsScalarTower.of_algebraMap_smul fun r x ↦ ?_
  rw [Ext.smul_eq_comp_mk₀, Ext.smul_eq_comp_mk₀]
  rfl

end CategoryTheory.Abelian.Ext
