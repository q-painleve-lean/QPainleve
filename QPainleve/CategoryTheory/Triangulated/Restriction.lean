/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Restricting a family of triangles away from the support of the middle terms

If a triangulated functor kills the middle vertices, the connecting
arrows identify the restricted first terms with the restricted third
terms shifted by -1, naturally over the indexing category.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

namespace Pretriangulated.Triangle

variable {D : Type*} [Category* D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [HasZeroObject D] [Pretriangulated D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]

/-- Support away from the restriction is exactly invertibility of the
restricted connecting map. -/
theorem isZero_obj₂_iff_isIso_map_mor₃ {T : Triangle C} (hT : T ∈ distTriang _) :
    IsZero (F.obj T.obj₂) ↔ IsIso (F.map T.mor₃) := by
  have h := (F.mapTriangle.obj T).isZero₂_iff_isIso₃ (F.map_distinguished _ hT)
  change IsZero (F.obj T.obj₂) ↔ IsIso (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app _) at h
  simpa using h

variable {J : Type*} [Category* J] {T : J ⥤ Triangle C}
    (hT : ∀ j, T.obj j ∈ distTriang _) (hX : ∀ j, IsZero (F.obj (T.obj j).obj₂))

/-- The restricted connecting isomorphism in a diagram of triangles. -/
def restrictionIso :
    (T ⋙ π₃) ⋙ F ≅ ((T ⋙ π₁) ⋙ F) ⋙ CategoryTheory.shiftFunctor D (1 : ℤ) :=
  NatIso.ofComponents (fun j ↦
    have := ((F.mapTriangle.obj (T.obj j)).isZero₂_iff_isIso₃
      (F.map_distinguished _ (hT j))).mp (hX j)
    asIso (F.mapTriangle.obj (T.obj j)).mor₃)
    (fun f ↦ ((F.mapTriangle.map (T.map f)).comm₃).symm)

@[simp] theorem restrictionIso_hom_app (j : J) :
    (restrictionIso F hT hX).hom.app j =
      F.map (T.obj j).mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app (T.obj j).obj₁ := by rfl

/-- After shifting back, recover the restricted first term directly. -/
def shiftedRestrictionIso :
    ((T ⋙ π₃) ⋙ F) ⋙ CategoryTheory.shiftFunctor D (-1 : ℤ) ≅ (T ⋙ π₁) ⋙ F :=
  Functor.isoWhiskerRight (restrictionIso F hT hX) (CategoryTheory.shiftFunctor D (-1 : ℤ)) ≪≫
    Functor.isoWhiskerLeft ((T ⋙ π₁) ⋙ F)
      (shiftFunctorCompIsoId D (1 : ℤ) (-1) (by decide))

@[simp] theorem shiftedRestrictionIso_hom_app (j : J) :
    (shiftedRestrictionIso F hT hX).hom.app j =
      (F.map (T.obj j).mor₃ ≫
        (F.commShiftIso (1 : ℤ)).hom.app (T.obj j).obj₁)⟦(-1 : ℤ)⟧' ≫
        (shiftFunctorCompIsoId D (1 : ℤ) (-1) (by decide)).hom.app
          (F.obj (T.obj j).obj₁) := by rfl

end Pretriangulated.Triangle

end CategoryTheory
