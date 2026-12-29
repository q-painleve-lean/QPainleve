/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-! # The essential image of an extension product -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory.ObjectProperty

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [HasShift C ℤ] [HasShift D ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive]
    (P Q : ObjectProperty C) (F : C ⥤ D) [F.CommShift ℤ]
    [HasZeroObject C] [HasZeroObject D] [Pretriangulated C] [Pretriangulated D]
    [F.IsTriangulated]

/-- A triangulated functor preserves presentations by a single extension. -/
theorem map_extensionProduct_le :
    (P.extensionProduct Q).map F ≤ (P.map F).extensionProduct (Q.map F) := by
  rintro Y ⟨X, hX, ⟨e⟩⟩
  obtain ⟨A, B, i, p, d, hT, hA, hB⟩ := (extensionProduct_iff _ _ _).mp hX
  apply ((P.map F).extensionProduct (Q.map F)).prop_of_iso e
  exact (extensionProduct_iff _ _ _).mpr ⟨F.obj A, F.obj B, F.map i, F.map p,
    F.map d ≫ (F.commShiftIso (1 : ℤ)).hom.app A, F.map_distinguished _ hT,
    P.prop_map_obj F hA, Q.prop_map_obj F hB⟩

/-- Surjectivity just on the possible connecting maps suffices to lift
all extensions of the two essential images. -/
theorem map_extensionProduct_eq_of_surjective
    (hs : ∀ A B, P A → Q B → Function.Surjective (F.map : (B ⟶ A⟦(1 : ℤ)⟧) → _)) :
    (P.extensionProduct Q).map F = (P.map F).extensionProduct (Q.map F) := by
  apply le_antisymm (map_extensionProduct_le P Q F)
  intro Y hY
  obtain ⟨A', B', i, p, d, hU, ⟨A, hA, ⟨a⟩⟩, ⟨B, hB, ⟨b⟩⟩⟩ :=
    (extensionProduct_iff _ _ _).mp hY
  let c := (F.commShiftIso (1 : ℤ)).app A
  obtain ⟨δ, hδ⟩ := hs A B hA hB (b.hom ≫ d ≫ a.inv⟦1⟧' ≫ c.inv)
  obtain ⟨X, j, q, hT⟩ := distinguished_cocone_triangle₂ δ
  have he : (F.mapTriangle.obj (Triangle.mk j q δ)).mor₃ ≫ a.hom⟦1⟧' = b.hom ≫ d := by
    change (F.map δ ≫ c.hom) ≫ a.hom⟦1⟧' = _
    simp [hδ, c]
  let e := isoTriangleOfIso₁₃ _ _ (F.map_distinguished _ hT) hU a b he
  exact ⟨X, (extensionProduct_iff _ _ _).mpr ⟨A, B, j, q, δ, hT, hA, hB⟩,
    ⟨Triangle.π₂.mapIso e⟩⟩

end CategoryTheory.ObjectProperty
