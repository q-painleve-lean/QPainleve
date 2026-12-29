/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TStructure.Amplitude.Bounds
public import QPainleve.CategoryTheory.Triangulated.TStructure.Amplitude.Truncation

/-! # Extreme cohomology under a functor with bounds on the heart -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (v : TStructure C) (t : TStructure D)

/-- Strictly below a cutoff, the upper bound drops by one. -/
theorem isLE_obj_truncLT_of_isLE_obj_heart {q : ℤ} (h : ∀ Y, v.heart Y → t.IsLE (F.obj Y) q)
    {X : C} (hX : v.plus X) (b : ℤ) : t.IsLE (F.obj ((v.truncLT b).obj X)) (b + q - 1) := by
  rw [show b + q - 1 = b - 1 + q by lia]
  exact F.isLE_obj_of_isLE_obj_heart v t h (v.plus_truncLT_obj hX b) (b - 1)

/-- Above degree `n - 1`, the lower bound rises by one. -/
theorem isGE_obj_truncGE_of_isGE_obj_heart {p : ℤ} (h : ∀ Y, v.heart Y → t.IsGE (F.obj Y) p)
    {X : C} (hX : v.minus X) (n : ℤ) :
    t.IsGE (F.obj ((v.truncGE n).obj X)) (n - 1 + p + 1) := by
  rw [show n - 1 + p + 1 = n + p by lia]
  exact F.isGE_obj_of_isGE_obj_heart v t h (v.minus_truncGE_obj hX n) n

variable [CategoryTheory.IsTriangulated D]

/-- An upper bound on the heart gives the comparison at the top
degree of a bounded object. -/
def topHomologyIso {q : ℤ} (h : ∀ Y, v.heart Y → t.IsLE (F.obj Y) q)
    {X : C} (hX : v.plus X) (b : ℤ) [v.IsLE X b] :
    (t.homologyZero.shift (b + q)).obj (F.obj X) ≅
      (t.homologyZero.shift q).obj (F.obj ((v.homologyZero.shift b).obj X).obj) := by
  refine v.homologyZeroShiftObjIsoOfIsLE t F X b (b + q) ?_ ≪≫
    ((F ⋙ t.homologyZero).shiftIso (-b) (b + q) q (by lia)).app _
  exact F.isLE_obj_truncLT_of_isLE_obj_heart v t h hX b

/-- A lower bound on the image of the heart gives the comparison at the
bottom degree of a bounded object. -/
def bottomHomologyIso {p : ℤ} (h : ∀ Y, v.heart Y → t.IsGE (F.obj Y) p)
    {X : C} (hX : v.minus X) (a n : ℤ) (ha : n - 1 = a) [v.IsGE X a] :
    (t.homologyZero.shift (a + p)).obj (F.obj X) ≅
      (t.homologyZero.shift p).obj (F.obj ((v.homologyZero.shift a).obj X).obj) := by
  subst a
  refine v.homologyZeroShiftObjIsoOfIsGE t F X n (n - 1 + p) ?_ ≪≫
    ((F ⋙ t.homologyZero).shiftIso (1 - n) (n - 1 + p) p (by lia)).app _
  exact F.isGE_obj_truncGE_of_isGE_obj_heart v t h hX n

/-- The upper comparison followed by the shift isomorphism computes the top map. -/
theorem topHomologyIso_hom {q : ℤ} (h : ∀ Y, v.heart Y → t.IsLE (F.obj Y) q)
    {X : C} (hX : v.plus X) (b : ℤ) [v.IsLE X b] :
    (F.topHomologyIso v t h hX b).hom =
      (v.homologyZeroShiftObjIsoOfIsLE t F X b (b + q)
        (F.isLE_obj_truncLT_of_isLE_obj_heart v t h hX b)).hom ≫
      ((F ⋙ t.homologyZero).shiftIso (-b) (b + q) q (by lia)).hom.app
        ((v.homologyZero.shift b).obj X).obj := by
  unfold topHomologyIso
  rfl

/-- At the cutoff immediately above the bottom degree, the bottom map is
the lower comparison followed by the shift isomorphism. -/
theorem bottomHomologyIso_hom {p : ℤ} (h : ∀ Y, v.heart Y → t.IsGE (F.obj Y) p)
    {X : C} (hX : v.minus X) (a n : ℤ) (ha : n - 1 = a) [v.IsGE X a] :
    letI : v.IsGE X (n - 1) := ha.symm ▸ (inferInstance : v.IsGE X a)
    (F.bottomHomologyIso v t h hX a n ha).hom =
      eqToHom (congrArg (fun i ↦ (t.homologyZero.shift (i + p)).obj (F.obj X)) ha.symm) ≫
      (v.homologyZeroShiftObjIsoOfIsGE t F X n (n - 1 + p)
        (F.isGE_obj_truncGE_of_isGE_obj_heart v t h hX n)).hom ≫
      ((F ⋙ t.homologyZero).shiftIso (1 - n) (n - 1 + p) p (by lia)).hom.app
        ((v.homologyZero.shift (n - 1)).obj X).obj ≫
      eqToHom (congrArg (fun i ↦ (t.homologyZero.shift p).obj
        (F.obj ((v.homologyZero.shift i).obj X).obj)) ha) := by
  subst a
  unfold bottomHomologyIso
  simp only [eqToHom_refl, Category.id_comp]
  erw [Category.comp_id]
  rfl

@[reassoc]
theorem topHomologyIso_hom_naturality {q : ℤ} (h : ∀ Y, v.heart Y → t.IsLE (F.obj Y) q)
    {X Y : C} (f : X ⟶ Y) (hX : v.plus X) (hY : v.plus Y) (b : ℤ)
    [v.IsLE X b] [v.IsLE Y b] :
    (t.homologyZero.shift (b + q)).map (F.map f) ≫ (F.topHomologyIso v t h hY b).hom =
      (F.topHomologyIso v t h hX b).hom ≫
        (t.homologyZero.shift q).map (F.map ((v.homologyZero.shift b).map f).hom) := by
  dsimp only [topHomologyIso]
  erw [Iso.trans_hom, Iso.trans_hom, v.homologyZeroShiftObjIsoOfIsLE_hom_naturality_assoc,
    Category.assoc]
  exact congrArg (_ ≫ ·) (((F ⋙ t.homologyZero).shiftIso (-b) (b + q) q
    (by lia)).hom.naturality ((v.homologyZero.shift b).map f).hom)

@[reassoc]
theorem bottomHomologyIso_hom_naturality {p : ℤ} (h : ∀ Y, v.heart Y → t.IsGE (F.obj Y) p)
    {X Y : C} (f : X ⟶ Y) (hX : v.minus X) (hY : v.minus Y) (a n : ℤ) (ha : n - 1 = a)
    [v.IsGE X a] [v.IsGE Y a] :
    (t.homologyZero.shift (a + p)).map (F.map f) ≫ (F.bottomHomologyIso v t h hY a n ha).hom =
      (F.bottomHomologyIso v t h hX a n ha).hom ≫
        (t.homologyZero.shift p).map (F.map ((v.homologyZero.shift a).map f).hom) := by
  subst a
  dsimp only [bottomHomologyIso]
  erw [Iso.trans_hom, Iso.trans_hom, v.homologyZeroShiftObjIsoOfIsGE_hom_naturality_assoc,
    Category.assoc]
  exact congrArg (_ ≫ ·) (((F ⋙ t.homologyZero).shiftIso (1 - n) (n - 1 + p) p
    (by lia)).hom.naturality ((v.homologyZero.shift (n - 1)).map f).hom)

end CategoryTheory.Functor
