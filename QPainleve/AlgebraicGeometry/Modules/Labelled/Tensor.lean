/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Tensor.Equivalence
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.CategoryTheory.Equivalence.FullSubcategory

/-! # Restriction of the line twist to a groupoid of labelled modules -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod.Labelled
open scoped CategoryTheory.Obj
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} (L : InvertibleSheaf Y) {A : Y.Modules} [MonObj A] {I G : Type*}
    (P : ObjectProperty (Mod.Labelled I G A)) [P.IsClosedUnderIsomorphisms]
    (hP : ∀ M, P M → P ((tensorBy L.obj).obj M))
    (hD : ∀ M, P M → P ((tensorBy L.dual.obj).obj M))

include hP hD in
/-- A condition preserved by tensoring with the line and its dual is also reflected,
by cancellation with the dual line. -/
theorem tensorBy_line_iff (M : Mod.Labelled I G A) :
    P ((tensorBy L.obj).obj M) ↔ P M :=
  ⟨fun h ↦ P.prop_of_iso ((tensorByCancelIso L.evaluationDualIso).app M) (hD _ h),
    hP M⟩

/-- On any isomorphism-closed, twist-invariant property take the dual
line for the inverse of tensoring. -/
def tensorLineEquivalence : P.FullSubcategory ≌ P.FullSubcategory := by
  refine (tensorByEquivalence L.evaluationDualIso
    ((β_ _ _) ≪≫ L.evaluationDualIso)).congrFullSubcategory ?_
  ext M
  rw [tensorByEquivalence_functor]
  exact tensorBy_line_iff L P hP hD M

local notation "E" => tensorLineEquivalence L P hP hD
local notation "T" => tensorByEquivalence (A := A) (I := I) (G := G) L.evaluationDualIso
  ((β_ _ _) ≪≫ L.evaluationDualIso)

@[simp] theorem tensorLineEquivalence_obj (M : P.FullSubcategory) :
    ((E).functor.obj M).obj = (tensorBy L.obj).obj M.obj := by
  simp only [tensorLineEquivalence, Equivalence.congrFullSubcategory_functor,
    tensorByEquivalence_functor]
  rfl

@[simp] theorem tensorLineEquivalence_inverse_obj (M : P.FullSubcategory) :
    ((E).inverse.obj M).obj = (tensorBy L.dual.obj).obj M.obj := by
  simp only [tensorLineEquivalence, Equivalence.congrFullSubcategory_inverse,
    tensorByEquivalence_inverse]
  rfl

@[simp] theorem tensorLineEquivalence_map {M N : P.FullSubcategory} (f : M ⟶ N) :
    ((E).functor.map f).hom =
      eqToHom (tensorLineEquivalence_obj L P hP hD M) ≫ (tensorBy L.obj).map f.hom ≫
        eqToHom (tensorLineEquivalence_obj L P hP hD N).symm := by
  have h : (E).functor ⋙ P.ι = P.ι ⋙ tensorBy L.obj := by
    simp only [tensorLineEquivalence, Equivalence.congrFullSubcategory_functor,
      tensorByEquivalence_functor]
    rfl
  exact Functor.congr_hom h f

@[simp] theorem tensorLineEquivalence_inverse_map {M N : P.FullSubcategory} (f : M ⟶ N) :
    ((E).inverse.map f).hom =
      eqToHom (tensorLineEquivalence_inverse_obj L P hP hD M) ≫ (tensorBy L.dual.obj).map f.hom ≫
        eqToHom (tensorLineEquivalence_inverse_obj L P hP hD N).symm := by
  have h : (E).inverse ⋙ P.ι = P.ι ⋙ tensorBy L.dual.obj := by
    simp only [tensorLineEquivalence, Equivalence.congrFullSubcategory_inverse,
      tensorByEquivalence_inverse]
    rfl
  exact Functor.congr_hom h f

@[simp] theorem tensorLineEquivalence_unitIso_hom_app_hom (M : P.FullSubcategory) :
    ((E).unitIso.hom.app M).hom =
      (T).unitIso.hom.app M.obj ≫
        eqToHom (by
          simp only [Functor.comp_obj, tensorLineEquivalence_obj,
            tensorLineEquivalence_inverse_obj, tensorByEquivalence_functor,
            tensorByEquivalence_inverse]) := by
  unfold tensorLineEquivalence
  erw [eqToHom_refl, Category.comp_id]
  exact Equivalence.congrFullSubcategory_unitIso_hom_app_hom _ _ M

@[simp] theorem tensorLineEquivalence_unitIso_inv_app_hom (M : P.FullSubcategory) :
    ((E).unitIso.inv.app M).hom =
      eqToHom (by
          simp only [Functor.comp_obj, tensorLineEquivalence_obj,
            tensorLineEquivalence_inverse_obj, tensorByEquivalence_functor,
            tensorByEquivalence_inverse]) ≫
        (T).unitIso.inv.app M.obj := by
  unfold tensorLineEquivalence
  erw [eqToHom_refl, Category.id_comp]
  exact Equivalence.congrFullSubcategory_unitIso_inv_app_hom _ _ M

@[simp] theorem tensorLineEquivalence_counitIso_hom_app_hom (M : P.FullSubcategory) :
    ((E).counitIso.hom.app M).hom =
      eqToHom (by
          simp only [Functor.comp_obj, tensorLineEquivalence_obj,
            tensorLineEquivalence_inverse_obj, tensorByEquivalence_functor,
            tensorByEquivalence_inverse]) ≫
        (T).counitIso.hom.app M.obj := by
  unfold tensorLineEquivalence
  erw [eqToHom_refl, Category.id_comp]
  exact Equivalence.congrFullSubcategory_counitIso_hom_app_hom _ _ M

@[simp] theorem tensorLineEquivalence_counitIso_inv_app_hom (M : P.FullSubcategory) :
    ((E).counitIso.inv.app M).hom =
      (T).counitIso.inv.app M.obj ≫
        eqToHom (by
          simp only [Functor.comp_obj, tensorLineEquivalence_obj,
            tensorLineEquivalence_inverse_obj, tensorByEquivalence_functor,
            tensorByEquivalence_inverse]) := by
  unfold tensorLineEquivalence
  erw [eqToHom_refl, Category.comp_id]
  exact Equivalence.congrFullSubcategory_counitIso_inv_app_hom _ _ M

end AlgebraicGeometry.Scheme.Modules
