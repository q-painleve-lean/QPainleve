/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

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

/-- Products of equal pairs of 2-cells in Cat agree. -/
theorem _root_.CategoryTheory.Cat.Hom₂.prod_congr {C D E H : Cat.{v', u'}}
    {f g : C ⟶ D} {h k : E ⟶ H}
    {α β : f ⟶ g} {γ δ : h ⟶ k} (p : α = β) (q : γ = δ) :
    (α.toNatTrans.prod γ.toNatTrans).toCatHom₂ =
      (β.toNatTrans.prod δ.toNatTrans).toCatHom₂ := by rw [p, q]

/-- Pairings of equal pairs of 2-cells in Cat agree. -/
theorem _root_.CategoryTheory.Cat.Hom₂.prod'_congr {C D H : Cat.{v', u'}}
    {f g : C ⟶ D} {h k : C ⟶ H}
    {α β : f ⟶ g} {γ δ : h ⟶ k} (p : α = β) (q : γ = δ) :
    (α.toNatTrans.prod' γ.toNatTrans).toCatHom₂ =
      (β.toNatTrans.prod' δ.toNatTrans).toCatHom₂ := by rw [p, q]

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
    exact Cat.Hom₂.prod_congr (F.map₂_id f) (G.map₂_id f)
  map₂_comp η θ := by
    exact Cat.Hom₂.prod_congr (F.map₂_comp η θ) (G.map₂_comp η θ)
  map₂_whisker_left {_ _ _} f {_ _} η := by
    exact Cat.Hom₂.prod_congr (F.map₂_whisker_left f η) (G.map₂_whisker_left f η)
  map₂_whisker_right η f := by
    exact Cat.Hom₂.prod_congr (F.map₂_whisker_right η f) (G.map₂_whisker_right η f)
  map₂_associator f g h := by
    exact Cat.Hom₂.prod_congr (F.map₂_associator f g h) (G.map₂_associator f g h)
  map₂_left_unitor f := by
    exact Cat.Hom₂.prod_congr (F.map₂_left_unitor f) (G.map₂_left_unitor f)
  map₂_right_unitor f := by
    exact Cat.Hom₂.prod_congr (F.map₂_right_unitor f) (G.map₂_right_unitor f)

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

@[simp] theorem fst_naturality_hom_toNatTrans_app {i j : B} (f : i ⟶ j)
    (X : F.obj i × G.obj i) :
    ((fst F G).naturality f).hom.toNatTrans.app X = eqToHom (by rfl) := by rfl

@[simp] theorem fst_naturality_inv_toNatTrans_app {i j : B} (f : i ⟶ j)
    (X : F.obj i × G.obj i) :
    ((fst F G).naturality f).inv.toNatTrans.app X = eqToHom (by rfl) := by rfl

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

@[simp] theorem snd_naturality_hom_toNatTrans_app {i j : B} (f : i ⟶ j)
    (X : F.obj i × G.obj i) :
    ((snd F G).naturality f).hom.toNatTrans.app X = eqToHom (by rfl) := by rfl

@[simp] theorem snd_naturality_inv_toNatTrans_app {i j : B} (f : i ⟶ j)
    (X : F.obj i × G.obj i) :
    ((snd F G).naturality f).inv.toNatTrans.app X = eqToHom (by rfl) := by rfl

variable {F G} {F' G' : B ⥤ᵖ Cat.{v', u'}}

/-- The product of two strong transformations on the same base. -/
def map (η : F ⟶ F') (θ : G ⟶ G') : pointwiseProd F G ⟶ pointwiseProd F' G' where
  app i := ((η.app i).toFunctor.prod (θ.app i).toFunctor).toCatHom
  naturality f := Cat.Hom.isoMk
    (NatIso.prod (Cat.Hom.toNatIso (η.naturality f)) (Cat.Hom.toNatIso (θ.naturality f)))
  naturality_naturality α := by
    exact Cat.Hom₂.prod_congr (η.naturality_naturality α) (θ.naturality_naturality α)
  naturality_id i := by
    exact Cat.Hom₂.prod_congr (η.naturality_id i) (θ.naturality_id i)
  naturality_comp f g := by
    exact Cat.Hom₂.prod_congr (η.naturality_comp f g) (θ.naturality_comp f g)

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

/-- The product of identity transformations is the identity. -/
@[simp] theorem map_id (F G : B ⥤ᵖ Cat.{v', u'}) :
    map (𝟙 F) (𝟙 G) = 𝟙 (pointwiseProd F G) := by
  rfl

/-- Products preserve composition of strong transformations. -/
@[simp] theorem map_comp {F'' G'' : B ⥤ᵖ Cat.{v', u'}} (η' : F' ⟶ F'') (θ' : G' ⟶ G'') :
    map (η ≫ η') (θ ≫ θ') = map η θ ≫ map η' θ' := by
  rfl

@[simp] theorem map_fst : map η θ ≫ fst F' G' = fst F G ≫ η := by
  refine StrongTrans.ext (fun i ↦ rfl) fun {i j} f ↦ heq_of_eq ?_
  apply Iso.ext
  ext x
  rw [StrongTrans.comp_naturality_hom_app, StrongTrans.comp_naturality_hom_app]
  change ((η.naturality f).hom.toNatTrans.app x.1) ≫ 𝟙 _ =
    (η.app j).toFunctor.map (𝟙 _) ≫ (η.naturality f).hom.toNatTrans.app x.1
  simp

@[simp] theorem map_snd : map η θ ≫ snd F' G' = snd F G ≫ θ := by
  refine StrongTrans.ext (fun i ↦ rfl) fun {i j} f ↦ heq_of_eq ?_
  apply Iso.ext
  ext x
  rw [StrongTrans.comp_naturality_hom_app, StrongTrans.comp_naturality_hom_app]
  change ((θ.naturality f).hom.toNatTrans.app x.2) ≫ 𝟙 _ =
    (θ.app j).toFunctor.map (𝟙 _) ≫ (θ.naturality f).hom.toNatTrans.app x.2
  simp

variable {H : B ⥤ᵖ Cat.{v', u'}}

/-- Pair two strong transformations with a common source. -/
def lift (α : H ⟶ F) (β : H ⟶ G) : H ⟶ pointwiseProd F G where
  app i := ((α.app i).toFunctor.prod' (β.app i).toFunctor).toCatHom
  naturality f := Cat.Hom.isoMk ((prodFunctorToFunctorProd _ _ _).mapIso
    (Iso.prod (Cat.Hom.toNatIso (α.naturality f)) (Cat.Hom.toNatIso (β.naturality f))))
  naturality_naturality p := by
    exact Cat.Hom₂.prod'_congr (α.naturality_naturality p) (β.naturality_naturality p)
  naturality_id i := by
    exact Cat.Hom₂.prod'_congr (α.naturality_id i) (β.naturality_id i)
  naturality_comp f g := by
    exact Cat.Hom₂.prod'_congr (α.naturality_comp f g) (β.naturality_comp f g)

@[simp] theorem lift_app_toFunctor (α : H ⟶ F) (β : H ⟶ G) (i : B) :
    ((lift α β).app i).toFunctor = (α.app i).toFunctor.prod' (β.app i).toFunctor := by rfl

@[simp] theorem lift_naturality_hom_toNatTrans_app (α : H ⟶ F) (β : H ⟶ G)
    {i j : B} (f : i ⟶ j) (X : H.obj i) :
    ((lift α β).naturality f).hom.toNatTrans.app X =
      eqToHom (Functor.congr_obj (lift_app_toFunctor α β j) ((H.map f).toFunctor.obj X)) ≫
      Prod.mkHom ((α.naturality f).hom.toNatTrans.app X)
        ((β.naturality f).hom.toNatTrans.app X) ≫
      eqToHom (congrArg ((pointwiseProd F G).map f).toFunctor.obj
        (Functor.congr_obj (lift_app_toFunctor α β i) X).symm) := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

@[simp] theorem lift_naturality_inv_toNatTrans_app (α : H ⟶ F) (β : H ⟶ G)
    {i j : B} (f : i ⟶ j) (X : H.obj i) :
    ((lift α β).naturality f).inv.toNatTrans.app X =
      eqToHom (congrArg ((pointwiseProd F G).map f).toFunctor.obj
        (Functor.congr_obj (lift_app_toFunctor α β i) X)) ≫
      Prod.mkHom ((α.naturality f).inv.toNatTrans.app X)
        ((β.naturality f).inv.toNatTrans.app X) ≫
      eqToHom (Functor.congr_obj (lift_app_toFunctor α β j) ((H.map f).toFunctor.obj X)).symm := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

@[simp] theorem lift_fst (α : H ⟶ F) (β : H ⟶ G) : lift α β ≫ fst F G = α := by
  refine StrongTrans.ext (fun i ↦ rfl) fun {i j} f ↦ heq_of_eq ?_
  apply Iso.ext
  ext x
  rw [StrongTrans.comp_naturality_hom_app]
  exact Category.comp_id _

@[simp] theorem lift_snd (α : H ⟶ F) (β : H ⟶ G) : lift α β ≫ snd F G = β := by
  refine StrongTrans.ext (fun i ↦ rfl) fun {i j} f ↦ heq_of_eq ?_
  apply Iso.ext
  ext x
  rw [StrongTrans.comp_naturality_hom_app]
  exact Category.comp_id _

@[simp] theorem lift_fst_snd (α : H ⟶ pointwiseProd F G) :
    lift (α ≫ fst F G) (α ≫ snd F G) = α := by
  refine StrongTrans.ext (fun i ↦ rfl) fun {i j} f ↦ heq_of_eq ?_
  apply Iso.ext
  ext x
  change Prod.mkHom (((α ≫ fst F G).naturality f).hom.toNatTrans.app x)
    (((α ≫ snd F G).naturality f).hom.toNatTrans.app x) = _
  rw [StrongTrans.comp_naturality_hom_app, StrongTrans.comp_naturality_hom_app]
  exact CategoryTheory.Prod.hom_ext (Category.comp_id _) (Category.comp_id _)

/-- The projections jointly determine a strong transformation into the product. -/
theorem hom_ext {α β : H ⟶ pointwiseProd F G}
    (p : α ≫ fst F G = β ≫ fst F G) (q : α ≫ snd F G = β ≫ snd F G) : α = β := by
  rw [← lift_fst_snd α, p, q, lift_fst_snd]

/-- The projections jointly determine a modification into the product. -/
theorem modification_ext {α β : H ⟶ pointwiseProd F G} {m n : α ⟶ β}
    (p : m ▷ fst F G = n ▷ fst F G) (q : m ▷ snd F G = n ▷ snd F G) : m = n := by
  apply StrongTrans.homCategory.ext
  intro i
  ext x
  exact CategoryTheory.Prod.hom_ext
    (congrArg (fun z ↦ (z.as.app i).toNatTrans.app x) p)
    (congrArg (fun z ↦ (z.as.app i).toNatTrans.app x) q)

/-- Pair modifications between the two components of a lift. -/
def lift₂ {α α' : H ⟶ F} {β β' : H ⟶ G} (m : α ⟶ α') (n : β ⟶ β') :
    lift α β ⟶ lift α' β' where
  as.app i := ((m.as.app i).toNatTrans.prod' (n.as.app i).toNatTrans).toCatHom₂
  as.naturality f := Cat.Hom₂.prod'_congr (m.as.naturality f) (n.as.naturality f)

variable {α α' : H ⟶ F} {β β' : H ⟶ G} (m : α ⟶ α') (n : β ⟶ β')

@[simp] theorem lift₂_as_app_toNatTrans_app (i : B) (X : H.obj i) :
    ((lift₂ m n).as.app i).toNatTrans.app X =
      eqToHom (Functor.congr_obj (lift_app_toFunctor α β i) X) ≫
      Prod.mkHom ((m.as.app i).toNatTrans.app X) ((n.as.app i).toNatTrans.app X) ≫
      eqToHom (Functor.congr_obj (lift_app_toFunctor α' β' i) X).symm := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

/-- Pairing identity modifications gives the identity on the lift. -/
@[simp] theorem lift₂_id (α : H ⟶ F) (β : H ⟶ G) :
    lift₂ (𝟙 α) (𝟙 β) = 𝟙 (lift α β) := by
  rfl

/-- Pairing modifications preserves vertical composition. -/
@[simp] theorem lift₂_comp {α'' : H ⟶ F} {β'' : H ⟶ G} (m' : α' ⟶ α'') (n' : β' ⟶ β'') :
    lift₂ (m ≫ m') (n ≫ n') = lift₂ m n ≫ lift₂ m' n' := by
  rfl

@[simp] theorem lift₂_fst :
    lift₂ m n ▷ fst F G =
      eqToHom (lift_fst α β) ≫ m ≫ eqToHom (lift_fst α' β').symm := by
  apply StrongTrans.homCategory.ext
  intro i
  simp only [StrongTrans.homCategory_comp_as_app, StrongTrans.eqToHom_as_app]
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

@[simp] theorem lift₂_snd :
    lift₂ m n ▷ snd F G =
      eqToHom (lift_snd α β) ≫ n ≫ eqToHom (lift_snd α' β').symm := by
  apply StrongTrans.homCategory.ext
  intro i
  simp only [StrongTrans.homCategory_comp_as_app, StrongTrans.eqToHom_as_app]
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

section

variable {γ δ : H ⟶ pointwiseProd F G}
    (p : γ ≫ fst F G ⟶ δ ≫ fst F G) (q : γ ≫ snd F G ⟶ δ ≫ snd F G)

/-- Assemble a modification between arbitrary product-valued transformations
from its two projections. -/
def liftModification : γ ⟶ δ :=
  eqToHom (lift_fst_snd γ).symm ≫ lift₂ p q ≫ eqToHom (lift_fst_snd δ)

@[simp] theorem liftModification_fst : liftModification p q ▷ fst F G = p := by
  simp only [liftModification, comp_whiskerRight, eqToHom_whiskerRight, lift₂_fst,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id]

@[simp] theorem liftModification_snd : liftModification p q ▷ snd F G = q := by
  simp only [liftModification, comp_whiskerRight, eqToHom_whiskerRight, lift₂_snd,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id]

/-- The identity on a product-valued transformation has identity projections. -/
@[simp] theorem liftModification_id (γ : H ⟶ pointwiseProd F G) :
    liftModification (𝟙 (γ ≫ fst F G)) (𝟙 (γ ≫ snd F G)) = 𝟙 γ := by
  apply modification_ext <;> simp

/-- Assembling modifications from projections preserves vertical composition. -/
@[simp] theorem liftModification_comp {ε : H ⟶ pointwiseProd F G}
    (p' : δ ≫ fst F G ⟶ ε ≫ fst F G) (q' : δ ≫ snd F G ⟶ ε ≫ snd F G) :
    liftModification (p ≫ p') (q ≫ q') = liftModification p q ≫ liftModification p' q' := by
  apply modification_ext <;> simp

@[simp] theorem liftModification_whiskerRight (η : γ ⟶ δ) :
    liftModification (η ▷ fst F G) (η ▷ snd F G) = η :=
  modification_ext (liftModification_fst _ _) (liftModification_snd _ _)

end

end pointwiseProd

end CategoryTheory.Pseudofunctor
