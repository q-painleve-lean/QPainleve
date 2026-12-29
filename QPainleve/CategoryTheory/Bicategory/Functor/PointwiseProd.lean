/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Pointwise binary products of category-valued pseudofunctors

The fibre over each object is a product category. Reindexing and the action on strong
transformations use the ordinary binary product of functors.
-/

public section

universe w v u v' u'

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] (F G : B ⥤ᵖ Cat.{v', u'})

private lemma prod_congr {C D E H : Cat.{v', u'}} {f g : C ⟶ D} {h k : E ⟶ H}
    {α β : f ⟶ g} {γ δ : h ⟶ k} (p : α = β) (q : γ = δ) :
    (α.toNatTrans.prod γ.toNatTrans).toCatHom₂ =
      (β.toNatTrans.prod δ.toNatTrans).toCatHom₂ := by rw [p, q]

/-- The binary product of two category-valued pseudofunctors on a common base. -/
@[simps! -isSimp map_toFunctor_obj map_toFunctor_map map₂_toNatTrans_app
  mapId_hom_toNatTrans_app mapId_inv_toNatTrans_app
  mapComp_hom_toNatTrans_app mapComp_inv_toNatTrans_app]
abbrev pointwiseProd : B ⥤ᵖ Cat.{v', u'} where
  obj i := Cat.of (F.obj i × G.obj i)
  map f := ((F.map f).toFunctor.prod (G.map f).toFunctor).toCatHom
  map₂ η := ((F.map₂ η).toNatTrans.prod (G.map₂ η).toNatTrans).toCatHom₂
  mapId i := Cat.Hom.isoMk
    (NatIso.prod (Cat.Hom.toNatIso (F.mapId i)) (Cat.Hom.toNatIso (G.mapId i)))
  mapComp f g := Cat.Hom.isoMk
    (NatIso.prod (Cat.Hom.toNatIso (F.mapComp f g)) (Cat.Hom.toNatIso (G.mapComp f g)))
  map₂_id f := by
    exact prod_congr (F.map₂_id f) (G.map₂_id f)
  map₂_comp η θ := by
    exact prod_congr (F.map₂_comp η θ) (G.map₂_comp η θ)
  map₂_whisker_left {_ _ _} f {_ _} η := by
    exact prod_congr (F.map₂_whisker_left f η) (G.map₂_whisker_left f η)
  map₂_whisker_right η f := by
    exact prod_congr (F.map₂_whisker_right η f) (G.map₂_whisker_right η f)
  map₂_associator f g h := by
    exact prod_congr (F.map₂_associator f g h) (G.map₂_associator f g h)
  map₂_left_unitor f := by
    exact prod_congr (F.map₂_left_unitor f) (G.map₂_left_unitor f)
  map₂_right_unitor f := by
    exact prod_congr (F.map₂_right_unitor f) (G.map₂_right_unitor f)

attribute [simp] pointwiseProd_map_toFunctor_obj pointwiseProd_map_toFunctor_map
attribute [simp↓] pointwiseProd_map₂_toNatTrans_app
  pointwiseProd_mapId_hom_toNatTrans_app pointwiseProd_mapId_inv_toNatTrans_app
  pointwiseProd_mapComp_hom_toNatTrans_app pointwiseProd_mapComp_inv_toNatTrans_app

namespace pointwiseProd

/-- Products preserve groupoid fibres. -/
instance (i : B) [IsGroupoid (F.obj i)] [IsGroupoid (G.obj i)] :
    IsGroupoid ((pointwiseProd F G).obj i) :=
  inferInstanceAs (IsGroupoid (F.obj i × G.obj i))

/-- The first projection of the pointwise product. -/
def fst : pointwiseProd F G ⟶ F where
  app i := (Prod.fst (F.obj i) (G.obj i)).toCatHom
  naturality _ := Iso.refl _
  naturality_naturality _ := by ext x; exact (Category.comp_id _).trans (Category.id_comp _).symm
  naturality_id i := by
    ext x
    change 𝟙 _ ≫ (F.mapId i).hom.toNatTrans.app x.1 =
      (F.mapId i).hom.toNatTrans.app x.1 ≫ 𝟙 _ ≫ 𝟙 _
    simp
  naturality_comp f g := by
    ext x
    change 𝟙 _ ≫ (F.mapComp f g).hom.toNatTrans.app x.1 =
      (F.mapComp f g).hom.toNatTrans.app x.1 ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
        (F.map g).toFunctor.map (𝟙 _) ≫ 𝟙 _
    simp

@[simp] theorem fst_app_toFunctor (i : B) :
    ((fst F G).app i).toFunctor = Prod.fst (F.obj i) (G.obj i) := by rfl

/-- The second projection of the pointwise product. -/
def snd : pointwiseProd F G ⟶ G where
  app i := (Prod.snd (F.obj i) (G.obj i)).toCatHom
  naturality _ := Iso.refl _
  naturality_naturality _ := by ext x; exact (Category.comp_id _).trans (Category.id_comp _).symm
  naturality_id i := by
    ext x
    change 𝟙 _ ≫ (G.mapId i).hom.toNatTrans.app x.2 =
      (G.mapId i).hom.toNatTrans.app x.2 ≫ 𝟙 _ ≫ 𝟙 _
    simp
  naturality_comp f g := by
    ext x
    change 𝟙 _ ≫ (G.mapComp f g).hom.toNatTrans.app x.2 =
      (G.mapComp f g).hom.toNatTrans.app x.2 ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
        (G.map g).toFunctor.map (𝟙 _) ≫ 𝟙 _
    simp

@[simp] theorem snd_app_toFunctor (i : B) :
    ((snd F G).app i).toFunctor = Prod.snd (F.obj i) (G.obj i) := by rfl

variable {F G} {F' G' : B ⥤ᵖ Cat.{v', u'}}

/-- The product of two strong transformations on the same base. -/
def map (η : F ⟶ F') (θ : G ⟶ G') : pointwiseProd F G ⟶ pointwiseProd F' G' where
  app i := ((η.app i).toFunctor.prod (θ.app i).toFunctor).toCatHom
  naturality f := Cat.Hom.isoMk
    (NatIso.prod (Cat.Hom.toNatIso (η.naturality f)) (Cat.Hom.toNatIso (θ.naturality f)))
  naturality_naturality α := by
    exact prod_congr (η.naturality_naturality α) (θ.naturality_naturality α)
  naturality_id i := by
    exact prod_congr (η.naturality_id i) (θ.naturality_id i)
  naturality_comp f g := by
    exact prod_congr (η.naturality_comp f g) (θ.naturality_comp f g)

variable (η : F ⟶ F') (θ : G ⟶ G')

@[simp] theorem map_app_toFunctor (i : B) :
    ((map η θ).app i).toFunctor = (η.app i).toFunctor.prod (θ.app i).toFunctor := by rfl

@[simp] theorem map_naturality_hom_toNatTrans_app {i j : B} (f : i ⟶ j)
    (X : F.obj i × G.obj i) :
    ((map η θ).naturality f).hom.toNatTrans.app X =
      eqToHom (Functor.congr_obj (map_app_toFunctor η θ j)
        (((pointwiseProd F G).map f).toFunctor.obj X)) ≫
      Prod.mkHom ((η.naturality f).hom.toNatTrans.app X.1)
        ((θ.naturality f).hom.toNatTrans.app X.2) ≫
      eqToHom (congrArg ((pointwiseProd F' G').map f).toFunctor.obj
        (Functor.congr_obj (map_app_toFunctor η θ i) X).symm) := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

@[simp] theorem map_naturality_inv_toNatTrans_app {i j : B} (f : i ⟶ j)
    (X : F.obj i × G.obj i) :
    ((map η θ).naturality f).inv.toNatTrans.app X =
      eqToHom (congrArg ((pointwiseProd F' G').map f).toFunctor.obj
        (Functor.congr_obj (map_app_toFunctor η θ i) X)) ≫
      Prod.mkHom ((η.naturality f).inv.toNatTrans.app X.1)
        ((θ.naturality f).inv.toNatTrans.app X.2) ≫
      eqToHom (Functor.congr_obj (map_app_toFunctor η θ j)
        (((pointwiseProd F G).map f).toFunctor.obj X)).symm := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

end pointwiseProd

end CategoryTheory.Pseudofunctor
