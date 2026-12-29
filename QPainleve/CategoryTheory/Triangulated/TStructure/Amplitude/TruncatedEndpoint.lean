/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TStructure.Amplitude.Endpoint

/-! # The extreme cohomology objects of the two truncations -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (v : TStructure C) (t : TStructure D)

variable [CategoryTheory.IsTriangulated D]

/-- The upper edge of the image of the lower truncation only sees the
last retained cohomology object. -/
def topHomologyTruncLTIso {q : ℤ} (h : ∀ Y, v.heart Y → t.IsLE (F.obj Y) q)
    {X : C} (hX : v.plus X) (n k : ℤ) (hk : n - 1 + q = k) :
    (t.homologyZero.shift k).obj (F.obj ((v.truncLT n).obj X)) ≅
      (t.homologyZero.shift q).obj (F.obj ((v.homologyZero.shift (n - 1)).obj X).obj) := by
  subst k
  have := v.isIso_homologyZero_shift_map_truncLTι X (n - 1) n (by lia)
  refine F.topHomologyIso v t h ?_ (n - 1) ≪≫
    (v.heart.ι ⋙ F ⋙ t.homologyZero.shift q).mapIso
      (asIso ((v.homologyZero.shift (n - 1)).map ((v.truncLTι n).app X)))
  exact v.plus_truncLT_obj hX n

/-- The lower edge of the image of the upper truncation only sees the
first retained cohomology object. -/
def bottomHomologyTruncGEIso [CategoryTheory.IsTriangulated C]
    {p : ℤ} (h : ∀ Y, v.heart Y → t.IsGE (F.obj Y) p)
    {X : C} (hX : v.minus X) (n k : ℤ) (hk : n + p = k) :
    (t.homologyZero.shift k).obj (F.obj ((v.truncGE n).obj X)) ≅
      (t.homologyZero.shift p).obj (F.obj ((v.homologyZero.shift n).obj X).obj) := by
  subst k
  have := v.isIso_homologyZero_shift_map_truncGEπ X n n le_rfl
  refine F.bottomHomologyIso v t h ?_ n (n + 1) (by lia) ≪≫
    (v.heart.ι ⋙ F ⋙ t.homologyZero.shift p).mapIso
      (asIso ((v.homologyZero.shift n).map ((v.truncGEπ n).app X))).symm
  exact v.minus_truncGE_obj hX n

/-- The left endpoint uses the cohomology map of the truncation inclusion. -/
theorem topHomologyTruncLTIso_hom {q : ℤ} (h : ∀ Y, v.heart Y → t.IsLE (F.obj Y) q)
    {X : C} (hX : v.plus X) (n : ℤ) :
    (F.topHomologyTruncLTIso v t h hX n (n - 1 + q) rfl).hom =
      (F.topHomologyIso v t h (v.plus_truncLT_obj hX n) (n - 1)).hom ≫
        (t.homologyZero.shift q).map
          (F.map ((v.homologyZero.shift (n - 1)).map ((v.truncLTι n).app X)).hom) := by
  unfold topHomologyTruncLTIso
  rfl

/-- The right endpoint uses the inverse cohomology map of the truncation projection. -/
theorem bottomHomologyTruncGEIso_hom [CategoryTheory.IsTriangulated C]
    {p : ℤ} (h : ∀ Y, v.heart Y → t.IsGE (F.obj Y) p)
    {X : C} (hX : v.minus X) (n : ℤ) :
    letI := v.isIso_homologyZero_shift_map_truncGEπ X n n le_rfl
    (F.bottomHomologyTruncGEIso v t h hX n (n + p) rfl).hom =
      (F.bottomHomologyIso v t h (v.minus_truncGE_obj hX n) n (n + 1) (by lia)).hom ≫
        (t.homologyZero.shift p).map
          (F.map
            (CategoryTheory.inv ((v.homologyZero.shift n).map ((v.truncGEπ n).app X))).hom) := by
  unfold bottomHomologyTruncGEIso
  rfl

@[reassoc]
theorem topHomologyTruncLTIso_hom_naturality {q : ℤ} (h : ∀ Y, v.heart Y → t.IsLE (F.obj Y) q)
    {X Y : C} (f : X ⟶ Y) (hX : v.plus X) (hY : v.plus Y) (n k : ℤ) (hk : n - 1 + q = k) :
    (t.homologyZero.shift k).map (F.map ((v.truncLT n).map f)) ≫
        (F.topHomologyTruncLTIso v t h hY n k hk).hom =
      (F.topHomologyTruncLTIso v t h hX n k hk).hom ≫
        (t.homologyZero.shift q).map (F.map ((v.homologyZero.shift (n - 1)).map f).hom) := by
  subst k
  dsimp only [topHomologyTruncLTIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
    Functor.comp_map]
  rw [F.topHomologyIso_hom_naturality_assoc v t h _ (v.plus_truncLT_obj hX n),
    Category.assoc]
  congr 1
  let G := v.homologyZero.shift (n - 1) ⋙ v.heart.ι ⋙ F ⋙ t.homologyZero.shift q
  exact (G.map_comp _ _).symm.trans
    ((congrArg G.map ((v.truncLTι n).naturality f)).trans (G.map_comp _ _))

@[reassoc]
theorem bottomHomologyTruncGEIso_hom_naturality [CategoryTheory.IsTriangulated C]
    {p : ℤ} (h : ∀ Y, v.heart Y → t.IsGE (F.obj Y) p)
    {X Y : C} (f : X ⟶ Y) (hX : v.minus X) (hY : v.minus Y) (n k : ℤ) (hk : n + p = k) :
    (t.homologyZero.shift k).map (F.map ((v.truncGE n).map f)) ≫
        (F.bottomHomologyTruncGEIso v t h hY n k hk).hom =
      (F.bottomHomologyTruncGEIso v t h hX n k hk).hom ≫
        (t.homologyZero.shift p).map (F.map ((v.homologyZero.shift n).map f).hom) := by
  subst k
  dsimp only [bottomHomologyTruncGEIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.comp_map]
  rw [F.bottomHomologyIso_hom_naturality_assoc v t h _ (v.minus_truncGE_obj hX n),
    Category.assoc]
  congr 1
  have := v.isIso_homologyZero_shift_map_truncGEπ X n n le_rfl
  have := v.isIso_homologyZero_shift_map_truncGEπ Y n n le_rfl
  let G := v.heart.ι ⋙ F ⋙ t.homologyZero.shift p
  refine (G.map_comp _ _).symm.trans ((congrArg G.map ?_).trans (G.map_comp _ _))
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, asIso_hom, asIso_hom,
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (v.homologyZero.shift n).map ((v.truncGEπ n).naturality f).symm

end CategoryTheory.Functor
