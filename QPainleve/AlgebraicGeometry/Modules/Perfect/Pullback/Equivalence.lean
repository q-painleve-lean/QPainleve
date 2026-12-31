/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Image
public import QPainleve.CategoryTheory.Adjunction.IsoLocus.Triangulated

/-! # Equivalence onto the thick subcategory of perfect pullbacks -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated CategoryTheory.MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Hom
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    (h : IsIso (f.derivedPullbackTotalDirectImageAdjunction.unit.app
      ((singleFunctor Y.Modules 0).obj (𝟙_ Y.Modules))))

/-- Derived pullback identifies perfect complexes with their image, with direct
image as inverse. The optional equality presents the same image by another
object property without changing the underlying functors. -/
@[expose] noncomputable def perfectEquivalenceMapDerivedPullback
    (P : ObjectProperty (DerivedCategory X.Modules) := (isPerfect Y).map f.derivedPullback)
    (e : (isPerfect Y).map f.derivedPullback = P := by rfl) :
    (isPerfect Y).FullSubcategory ≌ P.FullSubcategory :=
  f.derivedPullbackTotalDirectImageAdjunction.equivalenceOfIsoLocus _ _
    (fun _ hK ↦ e.le _ ((isPerfect Y).prop_map_obj _ hK))
    (fun K hK ↦ ((f.map_isPerfect_derivedPullback_iff h K).mp (e.ge K hK)).1)
    (f.isPerfect_le_isoLocus_derivedPullbackTotalDirectImageAdjunction_unit_iff.mpr h)
    (fun K hK ↦ (NatTrans.isoLocus_iff _ _).mpr
      ((f.map_isPerfect_derivedPullback_iff h K).mp (e.ge K hK)).2)

variable (P : ObjectProperty (DerivedCategory X.Modules))
    (e : (isPerfect Y).map f.derivedPullback = P)

local notation "E" => perfectEquivalenceMapDerivedPullback f h P e

@[simp]
lemma perfectEquivalenceMapDerivedPullback_functor_comp_ι :
    (E).functor ⋙ P.ι = ObjectProperty.ι (isPerfect Y) ⋙ f.derivedPullback := by
  exact Adjunction.equivalenceOfIsoLocus_functor_comp_ι _ _ _ _ _ _ _

@[simp]
lemma perfectEquivalenceMapDerivedPullback_inverse_comp_ι :
    (E).inverse ⋙ ObjectProperty.ι (isPerfect Y) = P.ι ⋙ f.totalDirectImage := by
  exact Adjunction.equivalenceOfIsoLocus_inverse_comp_ι _ _ _ _ _ _ _

@[simp]
lemma perfectEquivalenceMapDerivedPullback_functor_obj_obj
    (V : ObjectProperty.FullSubcategory (isPerfect Y)) :
    ((E).functor.obj V).obj = f.derivedPullback.obj V.obj := by
  exact Adjunction.equivalenceOfIsoLocus_functor_obj_obj _ _ _ _ _ _ _ _

@[reassoc]
lemma perfectEquivalenceMapDerivedPullback_functor_map_hom
    {V V' : ObjectProperty.FullSubcategory (isPerfect Y)} (φ : V ⟶ V') :
    ((E).functor.map φ).hom =
      eqToHom (by simp) ≫ f.derivedPullback.map φ.hom ≫ eqToHom (by simp) := by
  exact Adjunction.equivalenceOfIsoLocus_functor_map_hom _ _ _ _ _ _ _ _

@[simp]
lemma perfectEquivalenceMapDerivedPullback_inverse_obj_obj (K : P.FullSubcategory) :
    ((E).inverse.obj K).obj = f.totalDirectImage.obj K.obj := by
  exact Adjunction.equivalenceOfIsoLocus_inverse_obj_obj _ _ _ _ _ _ _ _

@[reassoc]
lemma perfectEquivalenceMapDerivedPullback_inverse_map_hom
    {K K' : P.FullSubcategory} (φ : K ⟶ K') :
    ((E).inverse.map φ).hom =
      eqToHom (by simp) ≫ f.totalDirectImage.map φ.hom ≫ eqToHom (by simp) := by
  exact Adjunction.equivalenceOfIsoLocus_inverse_map_hom _ _ _ _ _ _ _ _

@[reassoc]
lemma perfectEquivalenceMapDerivedPullback_unitIso_hom_app_hom
    (V : ObjectProperty.FullSubcategory (isPerfect Y)) :
    ((E).unitIso.hom.app V).hom =
      f.derivedPullbackTotalDirectImageAdjunction.unit.app V.obj ≫ eqToHom (by simp) := by
  exact Adjunction.equivalenceOfIsoLocus_unitIso_hom_app_hom _ _ _ _ _ _ _ _

@[reassoc]
lemma perfectEquivalenceMapDerivedPullback_counitIso_hom_app_hom
    (K : P.FullSubcategory) :
    ((E).counitIso.hom.app K).hom =
      eqToHom (by simp) ≫ f.derivedPullbackTotalDirectImageAdjunction.counit.app K.obj := by
  exact Adjunction.equivalenceOfIsoLocus_counitIso_hom_app_hom _ _ _ _ _ _ _ _

@[reassoc]
lemma perfectEquivalenceMapDerivedPullback_unitIso_inv_app_hom
    (V : (isPerfect Y).FullSubcategory) :
    have := (NatTrans.isoLocus_iff _ _).mp
      (f.isPerfect_le_isoLocus_derivedPullbackTotalDirectImageAdjunction_unit_iff.mpr
          h _ V.property)
    ((E).unitIso.inv.app V).hom =
      eqToHom (by simp) ≫ inv (f.derivedPullbackTotalDirectImageAdjunction.unit.app V.obj) := by
  exact Adjunction.equivalenceOfIsoLocus_unitIso_inv_app_hom _ _ _ _ _ _ _ _

@[reassoc]
lemma perfectEquivalenceMapDerivedPullback_counitIso_inv_app_hom
    (K : P.FullSubcategory) :
    have := ((f.map_isPerfect_derivedPullback_iff h _).mp (e.ge _ K.property)).2
    ((E).counitIso.inv.app K).hom =
      inv (f.derivedPullbackTotalDirectImageAdjunction.counit.app K.obj) ≫ eqToHom (by simp) := by
  exact Adjunction.equivalenceOfIsoLocus_counitIso_inv_app_hom _ _ _ _ _ _ _ _

/-- The pullback image of the perfect complexes is triangulated as soon as the
unit is invertible at the structure sheaf. -/
instance [hu : IsIso (f.derivedPullbackTotalDirectImageAdjunction.unit.app
    ((singleFunctor Y.Modules 0).obj (𝟙_ Y.Modules)))] :
    ((isPerfect Y).map f.derivedPullback).IsTriangulated := by
  rw [f.derivedPullbackTotalDirectImageAdjunction.map_eq_inverseImage_inf_isoLocus_counit
    (f.isPerfect_le_isoLocus_derivedPullbackTotalDirectImageAdjunction_unit_iff.mpr hu)]
  infer_instance

include h e in
/-- Transport the triangulated structure to any presentation of the pullback image. -/
theorem isTriangulated_of_map_isPerfect_derivedPullback_eq : P.IsTriangulated := by
  rw [← e]
  infer_instance

section

variable [P.IsStableUnderShift ℤ]

noncomputable instance : (E).functor.CommShift ℤ := by
  exact Adjunction.instCommShiftEquivalenceOfIsoLocusFunctor
    f.derivedPullbackTotalDirectImageAdjunction (isPerfect Y) P _ _ _ _ ℤ

noncomputable instance : (E).inverse.CommShift ℤ := by
  exact Adjunction.instCommShiftEquivalenceOfIsoLocusInverse
    f.derivedPullbackTotalDirectImageAdjunction (isPerfect Y) P _ _ _ _ ℤ

instance : (E).CommShift ℤ := by
  exact Adjunction.instCommShiftEquivalenceOfIsoLocus
    f.derivedPullbackTotalDirectImageAdjunction (isPerfect Y) P _ _ _ _ ℤ

end

instance [P.IsTriangulated] : (E).IsTriangulated := by
  exact Adjunction.instIsTriangulatedEquivalenceOfIsoLocus
    f.derivedPullbackTotalDirectImageAdjunction (isPerfect Y) P _ _ _ _

end AlgebraicGeometry.Scheme.Hom
