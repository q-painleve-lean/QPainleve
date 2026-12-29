/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Connecting isomorphisms for the images of distinguished triangles

If a triangulated functor kills the middle vertices, the connecting
arrows identify the images of the first terms with the images of the third
terms shifted by -1, naturally over the indexing category.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

namespace Functor

open Pretriangulated.Triangle

variable {D : Type*} [Category* D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [HasZeroObject D] [Pretriangulated D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]

variable {J : Type*} [Category* J] {T : J ⥤ Triangle C}
    (hT : ∀ j, T.obj j ∈ distTriang _) (hX : ∀ j, IsZero (F.obj (T.obj j).obj₂))

/-- The connecting isomorphism in a diagram of triangles. -/
def mapTriangleMor₃Iso :
    (T ⋙ π₃) ⋙ F ≅ ((T ⋙ π₁) ⋙ F) ⋙ CategoryTheory.shiftFunctor D (1 : ℤ) :=
  NatIso.ofComponents (fun j ↦
    have := ((F.mapTriangle.obj (T.obj j)).isZero₂_iff_isIso₃
      (F.map_distinguished _ (hT j))).mp (hX j)
    asIso (F.mapTriangle.obj (T.obj j)).mor₃)
    (fun f ↦ ((F.mapTriangle.map (T.map f)).comm₃).symm)

@[simp] theorem mapTriangleMor₃Iso_hom_app (j : J) :
    (F.mapTriangleMor₃Iso hT hX).hom.app j =
      F.map (T.obj j).mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app (T.obj j).obj₁ := by rfl

/-- After shifting back, recover the image of the first term directly. -/
def shiftMapTriangleMor₃Iso :
    ((T ⋙ π₃) ⋙ F) ⋙ CategoryTheory.shiftFunctor D (-1 : ℤ) ≅ (T ⋙ π₁) ⋙ F :=
  Functor.isoWhiskerRight (F.mapTriangleMor₃Iso hT hX) (CategoryTheory.shiftFunctor D (-1 : ℤ)) ≪≫
    Functor.isoWhiskerLeft ((T ⋙ π₁) ⋙ F)
      (shiftFunctorCompIsoId D (1 : ℤ) (-1) (by decide))

@[simp] theorem shiftMapTriangleMor₃Iso_hom_app (j : J) :
    (F.shiftMapTriangleMor₃Iso hT hX).hom.app j =
      (F.map (T.obj j).mor₃ ≫
        (F.commShiftIso (1 : ℤ)).hom.app (T.obj j).obj₁)⟦(-1 : ℤ)⟧' ≫
        (shiftFunctorCompIsoId D (1 : ℤ) (-1) (by decide)).hom.app
          (F.obj (T.obj j).obj₁) := by rfl

end Functor

end CategoryTheory
