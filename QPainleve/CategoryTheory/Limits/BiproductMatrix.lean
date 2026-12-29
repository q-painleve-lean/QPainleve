/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-! # Transporting matrices with prescribed comparisons on each summand -/

public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {I J : Type*} {X : I → C} {Y : J → C} {X' : I → D} {Y' : J → D}
    [HasBiproduct X] [HasBiproduct X'] [PreservesBiproduct X F]
    [HasBiproduct Y] [HasBiproduct Y'] [PreservesBiproduct Y F]
    (a : ∀ i, F.obj (X i) ≅ X' i) (b : ∀ j, F.obj (Y j) ≅ Y' j)

/-- A square comparing two matrices commutes exactly when each of
the squares on their entries commutes. -/
theorem map_comp_mapBiproduct_hom_comp_mapIso_hom_eq_iff (u : ⨁ X ⟶ ⨁ Y) (v : ⨁ X' ⟶ ⨁ Y') :
    F.map u ≫ (F.mapBiproduct Y ≪≫ biproduct.mapIso b).hom =
        (F.mapBiproduct X ≪≫ biproduct.mapIso a).hom ≫ v ↔
      ∀ i j, F.map (biproduct.ι X i ≫ u ≫ biproduct.π Y j) ≫ (b j).hom =
        (a i).hom ≫ biproduct.ι X' i ≫ v ≫ biproduct.π Y' j := by
  rw [← cancel_epi (F.mapBiproduct X).inv]
  simp only [Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  have e (j : J) :
      (F.mapBiproduct Y).hom ≫ (biproduct.map (f := F.obj ∘ Y) (g := Y') fun j ↦ (b j).hom) ≫
          biproduct.π Y' j =
        F.map (biproduct.π Y j) ≫ (b j).hom := by
    rw [biproduct.map_π, ← Category.assoc]
    exact congrArg (· ≫ (b j).hom) (biproduct.lift_π _ _)
  constructor
  · intro h i j
    have hh := congrArg (fun w ↦ biproduct.ι _ i ≫ w ≫ biproduct.π _ j) h
    simpa only [Category.assoc, e j, mapBiproduct_inv, biproduct.ι_desc_assoc,
      biproduct.mapIso_hom, biproduct.ι_map_assoc, map_comp] using hh
  · intro h
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    simpa only [Category.assoc, e j, mapBiproduct_inv, biproduct.ι_desc_assoc,
      biproduct.mapIso_hom, biproduct.ι_map_assoc, map_comp] using h i j

end CategoryTheory.Functor
