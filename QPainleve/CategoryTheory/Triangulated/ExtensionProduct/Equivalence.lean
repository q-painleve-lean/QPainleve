/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Triangle.MorphismSequence.Comparison
public import QPainleve.CategoryTheory.Triangulated.ExtensionProduct.Image
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-! # Equivalence on a semiorthogonal extension product

Suppose a triangulated functor compares the two diagonal blocks fully
faithfully, is bijective on the forward Hom groups, and is surjective
on degree −1 maps within the second block. If the opposite
direction vanishes both before and after applying the functor, then
the entire extension product is equivalent to the corresponding product
of the essential images.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory.ObjectProperty

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [HasShift C ℤ] [HasShift D ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive]
    (P Q : ObjectProperty C) (F : C ⥤ D) [F.CommShift ℤ]
    [HasZeroObject C] [HasZeroObject D] [Pretriangulated C] [Pretriangulated D]
    [F.IsTriangulated]

/-- The induced functor between extension products. -/
def extensionProductFunctor :
    (P.extensionProduct Q).FullSubcategory ⥤
      ((P.map F).extensionProduct (Q.map F)).FullSubcategory :=
  ((P.map F).extensionProduct (Q.map F)).lift ((P.extensionProduct Q).ι ⋙ F) fun X ↦
    map_extensionProduct_le P Q F _ ((P.extensionProduct Q).prop_map_obj F X.property)

@[simp] theorem extensionProductFunctor_obj_obj (X : (P.extensionProduct Q).FullSubcategory) :
    ((extensionProductFunctor P Q F).obj X).obj = F.obj X.obj := by rfl

@[simp] theorem extensionProductFunctor_map_hom
    {X Y : (P.extensionProduct Q).FullSubcategory} (f : X ⟶ Y) :
    ((extensionProductFunctor P Q F).map f).hom =
      eqToHom (extensionProductFunctor_obj_obj P Q F X) ≫ F.map f.hom ≫
        eqToHom (extensionProductFunctor_obj_obj P Q F Y).symm := by
  change F.map f.hom = 𝟙 _ ≫ F.map f.hom ≫ 𝟙 _
  simp

/-- Forgetting the extension presentations recovers the original functor. -/
def extensionProductFunctorCompι :
    extensionProductFunctor P Q F ⋙ ((P.map F).extensionProduct (Q.map F)).ι ≅
      (P.extensionProduct Q).ι ⋙ F :=
  ((P.map F).extensionProduct (Q.map F)).liftCompιIso ((P.extensionProduct Q).ι ⋙ F)
    fun X ↦ map_extensionProduct_le P Q F _ ((P.extensionProduct Q).prop_map_obj F X.property)

@[simp] theorem extensionProductFunctorCompι_hom_app (X : (P.extensionProduct Q).FullSubcategory) :
    (extensionProductFunctorCompι P Q F).hom.app X =
      eqToHom (extensionProductFunctor_obj_obj P Q F X) := by rfl

@[simp] theorem extensionProductFunctorCompι_inv_app (X : (P.extensionProduct Q).FullSubcategory) :
    (extensionProductFunctorCompι P Q F).inv.app X =
      eqToHom (extensionProductFunctor_obj_obj P Q F X).symm := by rfl

/-- Essential surjectivity requires comparison only on connecting morphisms. -/
theorem essSurj_extensionProductFunctor
    (hs : ∀ A B, P A → Q B → Function.Surjective (F.map : (B ⟶ A⟦(1 : ℤ)⟧) → _)) :
    (extensionProductFunctor P Q F).EssSurj := by
  rw [extensionProductFunctor, essSurj_lift_iff, Functor.essImage_ι_comp,
    map_extensionProduct_eq_of_surjective P Q F hs]

variable [P.IsStableUnderShiftBy (1 : ℤ)]
    (ho : Q ≤ P.rightOrthogonal)
    (ho' : Q.map F ≤ (P.map F).rightOrthogonal)
    (hP : ∀ A B, P A → P B → Function.Bijective (F.map : (A ⟶ B) → _))
    (hQ : ∀ A B, Q A → Q B → Function.Bijective (F.map : (A ⟶ B) → _))
    (hc : ∀ A B, Q A → P B → Function.Bijective (F.map : (A ⟶ B) → _))
    (hneg : ∀ B B', Q B → Q B' → Function.Surjective (F.map : (B ⟶ B'⟦(-1 : ℤ)⟧) → _))

include ho ho' hP hQ hc hneg

/-- Full faithfulness across the two-block extension product. -/
theorem map_bijective_of_extensionProduct {X Y : C}
    (hX : P.extensionProduct Q X) (hY : P.extensionProduct Q Y) :
    Function.Bijective (F.map : (X ⟶ Y) → _) := by
  obtain ⟨A, B, i, p, d, hT, hA, hB⟩ := (extensionProduct_iff _ _ _).mp hX
  obtain ⟨A', B', i', p', d', hU, hA', hB'⟩ := (extensionProduct_iff _ _ _).mp hY
  have ha := P.le_shift (1 : ℤ) A hA
  have ha' : P.map F ((F.obj A)⟦(1 : ℤ)⟧) :=
    ⟨_, ha, ⟨(F.commShiftIso (1 : ℤ)).app A⟩⟩
  have hb' := ho' _ (Q.prop_map_obj F hB')
  exact F.map_bijective_of_triangle_outerComponents hT hU
    (fun g ↦ ho _ hB' g ha) (fun g ↦ hb' g ha')
    (hP _ _ ha hA').surjective (hneg _ _ hB hB')
    (hc _ _ hB hA') (hP _ _ hA hA') (hQ _ _ hB hB')
    (hc _ _ hB (P.le_shift (1 : ℤ) _ hA')).injective
    (fun g ↦ ho _ hB' g hA) (fun g ↦ hb' g (P.prop_map_obj F hA))

theorem isEquivalence_extensionProductFunctor :
    (extensionProductFunctor P Q F).IsEquivalence where
  faithful := ⟨fun {X Y f g} h ↦ hom_ext _
    ((map_bijective_of_extensionProduct P Q F ho ho' hP hQ hc hneg X.property Y.property).injective
      (congrArg (fun u ↦ u.hom) h))⟩
  full := ⟨fun {X Y} f ↦ by
    obtain ⟨g, hg⟩ := (map_bijective_of_extensionProduct P Q F ho ho' hP hQ hc hneg
      X.property Y.property).surjective f.hom
    exact ⟨homMk g, hom_ext _ hg⟩⟩
  essSurj := essSurj_extensionProductFunctor P Q F fun A B hA hB ↦
    (hc B _ hB (P.le_shift (1 : ℤ) A hA)).surjective

/-- Equivalence with the extension product of the essential images. -/
def extensionProductEquivalence :
    (P.extensionProduct Q).FullSubcategory ≌
      ((P.map F).extensionProduct (Q.map F)).FullSubcategory :=
  have := isEquivalence_extensionProductFunctor P Q F ho ho' hP hQ hc hneg
  (extensionProductFunctor P Q F).asEquivalence

@[simp] theorem extensionProductEquivalence_functor :
    (extensionProductEquivalence P Q F ho ho' hP hQ hc hneg).functor =
      extensionProductFunctor P Q F := by rfl

end CategoryTheory.ObjectProperty
