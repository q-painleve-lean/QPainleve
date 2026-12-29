/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Tensor.Equivalence
public import TauCeti.AlgebraicGeometry.LineBundle.Dual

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
    (hP : ∀ (K : InvertibleSheaf Y) M, P M → P ((tensorBy K.obj).obj M))

include hP in
/-- A condition preserved by tensoring with every line is also reflected,
by cancellation with the dual line. -/
theorem tensorBy_line_iff (M : Mod.Labelled I G A) :
    P ((tensorBy L.obj).obj M) ↔ P M :=
  ⟨fun h ↦ P.prop_of_iso ((tensorByCancelIso L.evaluationDualIso).app M) (hP L.dual _ h),
    hP L M⟩

/-- On any isomorphism-closed, twist-invariant property take the dual
line for the inverse of tensoring. -/
@[expose] def tensorLineEquivalence : P.FullSubcategory ≌ P.FullSubcategory := by
  refine (tensorByEquivalence L.evaluationDualIso
    ((β_ _ _) ≪≫ L.evaluationDualIso)).congrFullSubcategory ?_
  ext M
  rw [tensorByEquivalence_functor]
  exact tensorBy_line_iff L P hP M

@[simp] theorem tensorLineEquivalence_obj (M : P.FullSubcategory) :
    ((tensorLineEquivalence L P hP).functor.obj M).obj = (tensorBy L.obj).obj M.obj := by rfl

@[simp] theorem tensorLineEquivalence_map {M N : P.FullSubcategory} (f : M ⟶ N) :
    ((tensorLineEquivalence L P hP).functor.map f).hom = (tensorBy L.obj).map f.hom := by rfl

@[simp] theorem tensorLineEquivalence_inverse_obj (M : P.FullSubcategory) :
    ((tensorLineEquivalence L P hP).inverse.obj M).obj = (tensorBy L.dual.obj).obj M.obj := by rfl

@[simp] theorem tensorLineEquivalence_inverse_map {M N : P.FullSubcategory} (f : M ⟶ N) :
    ((tensorLineEquivalence L P hP).inverse.map f).hom = (tensorBy L.dual.obj).map f.hom := by rfl

end AlgebraicGeometry.Scheme.Modules
