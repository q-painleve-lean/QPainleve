/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-! # Uniqueness of a fibre in a pretriangulated category -/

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

end CategoryTheory.Pretriangulated
