/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Action
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-! # Additivity of section operators -/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Mod

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
    {A : C} [MonObj A] (W : Mod C A)

/-- A sum of sections acts by the sum of their operators. -/
theorem operator_add (a b : 𝟙_ C ⟶ A) :
    operator W (a + b) = operator W a + operator W b := by
  simp only [operator_def, MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add,
    Preadditive.add_comp]

end CategoryTheory.Mod
