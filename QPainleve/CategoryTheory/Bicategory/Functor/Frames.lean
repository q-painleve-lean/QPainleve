/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Limits.CategoricalPullback.CostructuredArrow
public import QPainleve.CategoryTheory.Bicategory.Functor.PointwiseProd
public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

/-! # Frames and fibrewise splitting over a point of a groupoid-valued diagram -/

public noncomputable section

open CategoryTheory Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe u v

namespace TauCeti.Stack

variable {J : Type*} [Category* J] {F G : LocallyDiscrete Jᵒᵖ ⥤ᵖ Cat.{v, max u v}}
    (L : F ⟶ G) (p : terminal ⟶ G)

/-- Objects equipped with an identification of their image with the given point. -/
abbrev frames := twoFiberProduct.{u, v} L p

namespace frames

local notation "E" => frames L p
local notation "U" i:arg => CategoryTheory.Functor.obj
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app p i)) default

variable [∀ i, IsGroupoid (G.obj i)]

/-- A frame in one fibre is a costructured arrow to the point. -/
def fiberEquivalence (i : LocallyDiscrete Jᵒᵖ) :
    (E).obj i ≌ CostructuredArrow (L.app i).toFunctor (U i) :=
  Limits.CategoricalPullback.equivCostructuredArrow (L.app i).toFunctor (p.app i).toFunctor

local notation "e" => fiberEquivalence L p

@[simp] theorem fiberEquivalence_functor_obj_left (i : LocallyDiscrete Jᵒᵖ) (M : (E).obj i) :
    ((e i).functor.obj M).left = M.fst :=
  Limits.CategoricalPullback.equivCostructuredArrow_functor_obj_left
    (L.app i).toFunctor (p.app i).toFunctor M

@[simp] theorem fiberEquivalence_functor_obj_hom (i : LocallyDiscrete Jᵒᵖ) (M : (E).obj i) :
    ((e i).functor.obj M).hom =
      eqToHom (congrArg (L.app i).toFunctor.obj (fiberEquivalence_functor_obj_left L p i M)) ≫
        M.iso.hom ≫ (p.app i).toFunctor.map (eqToHom (Subsingleton.elim _ default)) :=
  Limits.CategoricalPullback.equivCostructuredArrow_functor_obj_hom
    (L.app i).toFunctor (p.app i).toFunctor M

@[simp] theorem fiberEquivalence_functor_map_left (i : LocallyDiscrete Jᵒᵖ)
    {M N : (E).obj i} (f : M ⟶ N) :
    ((e i).functor.map f).left =
      eqToHom (fiberEquivalence_functor_obj_left L p i M) ≫ f.fst ≫
        eqToHom (fiberEquivalence_functor_obj_left L p i N).symm :=
  Limits.CategoricalPullback.equivCostructuredArrow_functor_map_left
    (L.app i).toFunctor (p.app i).toFunctor f

local notation "CA" i:arg => CostructuredArrow
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app L i)) (U i)

@[simp] theorem fiberEquivalence_inverse_obj_fst (i : LocallyDiscrete Jᵒᵖ) (M : CA i) :
    ((e i).inverse.obj M).fst = M.left :=
  Limits.CategoricalPullback.equivCostructuredArrow_inverse_obj_fst
    (L.app i).toFunctor (p.app i).toFunctor M

@[simp] theorem fiberEquivalence_inverse_obj_snd (i : LocallyDiscrete Jᵒᵖ) (M : CA i) :
    ((e i).inverse.obj M).snd = default :=
  Limits.CategoricalPullback.equivCostructuredArrow_inverse_obj_snd
    (L.app i).toFunctor (p.app i).toFunctor M

@[simp] theorem fiberEquivalence_inverse_obj_iso_hom (i : LocallyDiscrete Jᵒᵖ) (M : CA i) :
    ((e i).inverse.obj M).iso.hom =
      eqToHom (congrArg (L.app i).toFunctor.obj (fiberEquivalence_inverse_obj_fst L p i M)) ≫
        M.hom ≫ eqToHom (congrArg (p.app i).toFunctor.obj
          (fiberEquivalence_inverse_obj_snd L p i M).symm) :=
  Limits.CategoricalPullback.equivCostructuredArrow_inverse_obj_iso_hom
    (L.app i).toFunctor (p.app i).toFunctor M

@[simp] theorem fiberEquivalence_inverse_map_fst (i : LocallyDiscrete Jᵒᵖ)
    {M N : CA i} (f : M ⟶ N) :
    ((e i).inverse.map f).fst =
      eqToHom (fiberEquivalence_inverse_obj_fst L p i M) ≫ f.left ≫
        eqToHom (fiberEquivalence_inverse_obj_fst L p i N).symm :=
  Limits.CategoricalPullback.equivCostructuredArrow_inverse_map_fst
    (L.app i).toFunctor (p.app i).toFunctor f

/-- Under the equivalence the projection is the usual forgetful functor. -/
theorem fiberEquivalence_comp_proj (i : LocallyDiscrete Jᵒᵖ) :
    (e i).functor ⋙ CostructuredArrow.proj _ _ =
      ((twoFiberProduct.fst L p).app i).toFunctor :=
  Limits.CategoricalPullback.equivCostructuredArrow_comp_proj
    (L.app i).toFunctor (p.app i).toFunctor

variable (A : pointwiseProd F G ⟶ F)

/-- Forget the frame and act by the specified object. -/
abbrev act : pointwiseProd (E) G ⟶ F :=
  pointwiseProd.map (twoFiberProduct.fst L p) (𝟙 G) ≫ A

local notation "T" => act L p A

omit [∀ i, IsGroupoid (G.obj i)] in
/-- Apply the action to the underlying object and the second component. -/
theorem act_app_toFunctor (i : LocallyDiscrete Jᵒᵖ) :
    ((T).app i).toFunctor =
      ((twoFiberProduct.fst L p).app i).toFunctor.prod (𝟭 (G.obj i)) ⋙ (A.app i).toFunctor := by
  exact congrArg (· ⋙ (A.app i).toFunctor)
    (pointwiseProd.map_app_toFunctor (twoFiberProduct.fst L p) (𝟙 G) i)

/-- The factorization through the usual category of frames in one fibre. -/
theorem act_app_toFunctor_eq_comp (i : LocallyDiscrete Jᵒᵖ) :
    ((T).app i).toFunctor =
      (fiberEquivalence L p i).functor.prod (𝟭 (G.obj i)) ⋙
        (CostructuredArrow.proj (L.app i).toFunctor (U i)).prod (𝟭 (G.obj i)) ⋙
          (A.app i).toFunctor := by
  rw [act_app_toFunctor, ← fiberEquivalence_comp_proj]
  rfl

/-- To split the whole family it suffices to split each fibre using the
given action on ordinary frames. -/
def equivalence (h : ∀ i : LocallyDiscrete Jᵒᵖ,
    ((CostructuredArrow.proj (L.app i).toFunctor (U i)).prod (𝟭 (G.obj i)) ⋙
      (A.app i).toFunctor).IsEquivalence) :
    Bicategory.Equivalence (pointwiseProd (E) G) F := by
  have : ∀ i, ((T).app i).toFunctor.IsEquivalence := by
    intro i
    rw [act_app_toFunctor_eq_comp]
    let d := (fiberEquivalence L p i).prod (CategoryTheory.Equivalence.refl (C := (G.obj i)))
    have := h i
    exact CategoryTheory.Functor.isEquivalence_trans d.functor _
  exact (T).equivalenceOfIsEquivalence

@[simp] theorem equivalence_hom (h : ∀ i : LocallyDiscrete Jᵒᵖ,
    ((CostructuredArrow.proj (L.app i).toFunctor (U i)).prod (𝟭 (G.obj i)) ⋙
      (A.app i).toFunctor).IsEquivalence) :
    (equivalence L p A h).hom = T := by rfl

end frames

end TauCeti.Stack
