/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.HomCongr

/-! # Morphisms out of objects with invertible counit -/

public section

open CategoryTheory

/-- A right adjoint is bijective on morphisms out of each object where the
counit is invertible. -/
theorem CategoryTheory.Adjunction.map_bijective_of_isIso_counit_app
    {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (K L : D) [IsIso (adj.counit.app K)] :
    Function.Bijective (G.map : (K ⟶ L) → _) := by
  let e := (Iso.homCongr (asIso (adj.counit.app K)).symm (Iso.refl L)).trans
    (adj.homEquiv _ L)
  suffices (G.map : (K ⟶ L) → _) = e from this.symm ▸ e.bijective
  funext f
  change _ = adj.homEquiv _ _ (adj.counit.app K ≫ f ≫ 𝟙 _)
  rw [Category.comp_id, adj.homEquiv_naturality_right, adj.homEquiv_unit,
    adj.right_triangle_components, Category.id_comp]
