/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TStructure.GradedPiece
public import QPainleve.CategoryTheory.Triangulated.InverseImage

/-! # Cohomological bounds for a triangulated functor on a bounded object -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (v : TStructure C) (t : TStructure D)

variable [CategoryTheory.IsTriangulated C]

/-- An upper bound for the image of a complex can be obtained from different
bounds on the images of its individual cohomology objects. -/
theorem isLE_obj_of_isLE_obj_homologyZero_shift (X : C) (a b k : ℤ)
    [v.IsGE X a] [v.IsLE X b]
    (h : ∀ i ∈ Set.Icc a b, t.IsLE (F.obj ((v.homologyZero.shift i).obj X).obj) (k - i)) :
    t.IsLE (F.obj X) k := by
  apply (t.le_iff_isLE _ _).mp
  apply v.prop_of_shift_homologyZero_of_isGE_of_isLE ((t.le k).inverseImage F) X a b
  intro i hi
  let Y := ((v.homologyZero.shift i).obj X).obj
  have := h i hi
  have : t.IsLE ((F ⋙ shiftFunctor D (-i)).obj Y) k :=
    t.isLE_shift (F.obj Y) (k - i) (-i) k
  apply (t.le_iff_isLE _ _).mpr
  exact t.isLE_of_iso (((F.commShiftIso (-i)).app Y).symm) k

/-- A lower bound for the image of a complex can be obtained from different
bounds on the images of its individual cohomology objects. -/
theorem isGE_obj_of_isGE_obj_homologyZero_shift (X : C) (a b k : ℤ)
    [v.IsGE X a] [v.IsLE X b]
    (h : ∀ i ∈ Set.Icc a b, t.IsGE (F.obj ((v.homologyZero.shift i).obj X).obj) (k - i)) :
    t.IsGE (F.obj X) k := by
  apply (t.ge_iff_isGE _ _).mp
  apply v.prop_of_shift_homologyZero_of_isGE_of_isLE ((t.ge k).inverseImage F) X a b
  intro i hi
  let Y := ((v.homologyZero.shift i).obj X).obj
  have := h i hi
  have : t.IsGE ((F ⋙ shiftFunctor D (-i)).obj Y) k :=
    t.isGE_shift (F.obj Y) (k - i) (-i) k
  apply (t.ge_iff_isGE _ _).mpr
  exact t.isGE_of_iso (((F.commShiftIso (-i)).app Y).symm) k

/-- A uniform upper bound on the image of the heart increases each upper
bound by that amount. Only the object under consideration needs a lower bound. -/
theorem isLE_obj_of_isLE_obj_heart {q : ℤ}
    (h : ∀ Y, v.heart Y → t.IsLE (F.obj Y) q) {X : C} (hX : v.plus X)
    (b : ℤ) [v.IsLE X b] : t.IsLE (F.obj X) (b + q) := by
  obtain ⟨a, ha⟩ := hX
  apply F.isLE_obj_of_isLE_obj_homologyZero_shift v t X a b
  intro i hi
  let Y := (v.homologyZero.shift i).obj X
  have := h Y.obj Y.property
  exact t.isLE_of_le (F.obj Y.obj) q _ (by have := hi.2; lia)

/-- A uniform lower bound on the image of the heart increases each lower
bound by that amount. Only the object under consideration needs an upper bound. -/
theorem isGE_obj_of_isGE_obj_heart {p : ℤ}
    (h : ∀ Y, v.heart Y → t.IsGE (F.obj Y) p) {X : C} (hX : v.minus X)
    (a : ℤ) [v.IsGE X a] : t.IsGE (F.obj X) (a + p) := by
  obtain ⟨b, hb⟩ := hX
  apply F.isGE_obj_of_isGE_obj_homologyZero_shift v t X a b
  intro i hi
  let Y := (v.homologyZero.shift i).obj X
  have := h Y.obj Y.property
  exact t.isGE_of_ge (F.obj Y.obj) _ p (by have := hi.1; lia)

end CategoryTheory.Functor
