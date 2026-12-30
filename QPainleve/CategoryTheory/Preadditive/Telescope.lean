/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Telescope
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! # Telescope maps and compatible families -/

public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] [Preadditive C]

/-- An additive functor preserving the coproduct takes the telescope map
to the identity if it kills every transition. -/
theorem Functor.map_telescopeMap_eq_id {A : Type*} [Category* A] [Preadditive A]
    (H : C ⥤ A) [H.Additive] (D : ℕ ⥤ C) [HasCoproduct D.obj]
    [PreservesColimit (Discrete.functor D.obj) H]
    (hz : ∀ i : ℕ, H.map (D.map (homOfLE (i.le_add_right 1))) = 0) :
    H.map D.telescopeMap = 𝟙 _ := by
  apply Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit H D.obj)
  intro i
  change H.map (Sigma.ι D.obj i) ≫ _ = H.map (Sigma.ι D.obj i) ≫ _
  rw [← H.map_comp, Functor.ι_telescopeMap, H.map_sub, H.map_comp, hz, zero_comp,
    sub_zero, Category.comp_id]

/-- Every component of a compatible family of maps out of a sequence is
zero when the telescope map is epic. -/
theorem Functor.eq_zero_of_epi_telescopeMap (D : ℕ ⥤ C) [HasCoproduct D.obj]
    [Epi D.telescopeMap] {Z : C} (u : ∀ i, D.obj i ⟶ Z)
    (hu : ∀ i : ℕ, D.map (homOfLE (i.le_add_right 1)) ≫ u (i + 1) = u i) :
    ∀ i, u i = 0 := by
  have h : Sigma.desc u = 0 := by
    rw [← cancel_epi D.telescopeMap, comp_zero]
    apply Sigma.hom_ext
    intro i
    simp [Preadditive.sub_comp, hu]
  intro i
  rw [← Sigma.ι_comp_desc u i, h, comp_zero]

end CategoryTheory
