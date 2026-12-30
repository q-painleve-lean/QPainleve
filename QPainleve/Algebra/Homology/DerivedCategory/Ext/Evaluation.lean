/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import QPainleve.CategoryTheory.Triangulated.HomShift.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-! # Evaluation of a two-extension in the derived category -/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Pretriangulated DerivedCategory

universe u v w w'

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  [HasDerivedCategory.{w'} C] {P D : C}

local notation "F" => singleFunctor C (0 : ℤ)

variable (k : Type*) [Ring k] [Linear k C]

/-- Every nonzero connecting morphism to a double shift is represented by
a nonzero two-extension. Its evaluation is Yoneda composition in degree zero. -/
theorem exists_ne_zero_hom_comp_mk₀_eq_evaluation
    (δ : (F).obj P ⟶ ((F).obj D)⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧) (hδ : δ ≠ 0) :
    ∃ η : Ext.{w} P D 2, η ≠ 0 ∧ ∀ {N : C} (s : D ⟶ N),
      (η.comp (mk₀ s) (add_zero _)).hom =
        HomShift.evaluation k ((F).obj N) δ ((F).map s) := by
  let e := (shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) 1 2 rfl).app ((F).obj D)
  obtain ⟨η, hη⟩ := (homEquiv.{w', w} (X := P) (Y := D) (n := 2)).surjective (δ ≫ e.inv)
  change η.hom = δ ≫ e.inv at hη
  refine ⟨η, ?_, ?_⟩
  · intro h
    rw [h, zero_hom] at hη
    exact hδ ((cancel_mono e.inv).mp (by rw [Limits.zero_comp, hη]))
  · intro N s
    rw [← hom_comp_singleFunctor_map_shift, hη]
    simpa only [Category.id_comp, HomShift.evaluation_apply, Functor.map_id,
      Category.comp_id] using!
      (HomShift.evaluation_comp (k := k) (δ := δ) (𝟙 ((F).obj D)) ((F).map s)).symm

end CategoryTheory.Abelian.Ext
