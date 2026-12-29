/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import TauCeti.CategoryTheory.Triangulated.Triangle.Iso

/-! # Rotation and uniqueness of a fibre in a pretriangulated category -/

public section

open CategoryTheory Limits

namespace CategoryTheory.Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Two distinguished triangles with the same second morphism have isomorphic first
vertices. The isomorphism need not be unique. -/
theorem nonempty_iso_of_distinguished_same_mor₂ {U V Y Z : C}
    {f : U ⟶ Y} {f' : V ⟶ Y} {g : Y ⟶ Z} {δ : Z ⟶ U⟦(1 : ℤ)⟧} {δ' : Z ⟶ V⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g δ ∈ distTriang C) (hT' : Triangle.mk f' g δ' ∈ distTriang C) :
    Nonempty (U ≅ V) := by
  let e := isoTriangleOfIso₁₂ _ _ (rot_of_distTriang _ hT) (rot_of_distTriang _ hT')
    (Iso.refl _) (Iso.refl _) (by simp)
  exact ⟨Triangle.π₁.mapIso ((rotate _).preimageIso e)⟩

/-- If the third vertex of a triangle is identified with a suspension,
realize the prescribed identification by a boundary, keeping the first
arrow unchanged. -/
theorem exists_distinguished_mk_of_iso_shift
    {T : Triangle C} (hT : T ∈ distTriang _) {Y : C} (e : T.obj₃ ≅ Y⟦(1 : ℤ)⟧) :
    ∃ i : Y ⟶ T.obj₁, Triangle.mk i T.mor₁ (T.mor₂ ≫ e.hom) ∈ distTriang _ := by
  let f := e.inv ≫ T.mor₃
  refine ⟨(shiftFunctor C (1 : ℤ)).preimage (-f), ?_⟩
  apply (rotate_distinguished_triangle _).mpr
  change Triangle.mk T.mor₁ (T.mor₂ ≫ e.hom)
    (-((shiftFunctor C (1 : ℤ)).map ((shiftFunctor C (1 : ℤ)).preimage (-f)))) ∈ distTriang _
  rw [Functor.map_preimage, neg_neg]
  simpa only [Iso.refl_hom, Iso.refl_inv, Functor.map_id, Category.id_comp,
    Category.comp_id] using distinguished_mk_of_iso hT (Iso.refl _) (Iso.refl _) e

end CategoryTheory.Pretriangulated
