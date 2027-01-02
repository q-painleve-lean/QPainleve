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

/-- The zero section acts by the zero operator. -/
@[simp] theorem operator_zero : operator W 0 = 0 := by
  simp only [operator_def, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
    Limits.comp_zero]

/-- A sum of sections acts by the sum of their operators. -/
@[simp] theorem operator_add (a b : 𝟙_ C ⟶ A) :
    operator W (a + b) = operator W a + operator W b := by
  simp only [operator_def, MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add,
    Preadditive.add_comp]

/-- Negating a section negates its operator. -/
@[simp] theorem operator_neg (a : 𝟙_ C ⟶ A) :
    operator W (-a) = -operator W a :=
  eq_neg_of_add_eq_zero_left (by rw [← operator_add, neg_add_cancel, operator_zero])

/-- A difference of sections acts by the difference of their operators. -/
@[simp] theorem operator_sub (a b : 𝟙_ C ⟶ A) :
    operator W (a - b) = operator W a - operator W b := by
  rw [sub_eq_add_neg, operator_add, operator_neg, ← sub_eq_add_neg]

/-- A finite sum of sections acts by the sum of their operators. -/
@[simp] theorem operator_sum {ι : Type*} (s : Finset ι) (f : ι → (𝟙_ C ⟶ A)) :
    operator W (∑ i ∈ s, f i) = ∑ i ∈ s, operator W (f i) :=
  map_sum (AddMonoidHom.mk' (operator W) (operator_add W)) f s

end CategoryTheory.Mod
