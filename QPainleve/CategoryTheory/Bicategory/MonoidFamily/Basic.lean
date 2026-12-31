/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.BaseChange
public import QPainleve.CategoryTheory.Bicategory.Monoidal.Composition
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import TauCeti.CategoryTheory.Bicategory.Functor.Cat

/-!
# Modules over a family of monoid objects

A monoid in each fibre acts on modules in that fibre. For a change of base
the new monoid maps to the image of the old one. This direction allows
restriction of scalars even when the comparison is not invertible.
-/

public noncomputable section

open CategoryTheory Bicategory
open scoped CategoryTheory.Obj

namespace CategoryTheory.Pseudofunctor

universe u v

variable {B : Type*} [Category* B] (F : LocallyDiscrete B ⥤ᵖ Cat.{v, u})
    [∀ X, MonoidalCategory (F.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.LaxMonoidal]

/-- The unit and composition comparisons respect the lax monoidal transition functors. -/
class HasMonoidalComparisons : Prop where
  /-- The identity comparison is monoidal. -/
  mapId (X : LocallyDiscrete B) :
    NatTrans.IsMonoidal (F₂ := 𝟭 (F.obj X)) (F.mapId X).hom.toNatTrans
  /-- The composition comparison is monoidal. -/
  mapComp {X Y Z : LocallyDiscrete B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    NatTrans.IsMonoidal (F₂ := (F.map f).toFunctor ⋙ (F.map g).toFunctor)
      (F.mapComp f g).hom.toNatTrans

/-- A monoidal pseudofunctor supplies monoidal comparisons for its transitions. -/
instance {H : LocallyDiscrete B ⥤ᵖ Cat.{v, u}} [∀ X, MonoidalCategory (H.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (H.map f).toFunctor.Monoidal] [H.IsMonoidal] :
    H.HasMonoidalComparisons where
  mapId := H.isMonoidal_mapId_hom
  mapComp := H.isMonoidal_mapComp_hom

/-- Monoid objects with compatible maps from the new scalars to the old
scalars transported along each arrow. -/
structure MonoidFamily where
  /-- The scalars in each fibre. -/
  obj (X : LocallyDiscrete B) : Mon (F.obj X)
  /-- The map used to restrict scalars. -/
  map {X Y : LocallyDiscrete B} (f : X ⟶ Y) : obj Y ⟶ (F.map f).toFunctor.mapMon.obj (obj X)
  /-- The comparison along an identity agrees with the unit of the pseudofunctor. -/
  map_id (X : LocallyDiscrete B) :
    (map (𝟙 X)).hom ≫ (F.mapId X).hom.toNatTrans.app (obj X).X = 𝟙 _
  /-- The comparison for a composite agrees with the iterated comparison. -/
  map_comp {X Y Z : LocallyDiscrete B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (map (f ≫ g)).hom ≫ (F.mapComp f g).hom.toNatTrans.app (obj X).X =
      (map g).hom ≫ (F.map g).toFunctor.map (map f).hom

namespace MonoidFamily

variable {F} (A : MonoidFamily F)
    {X Y Z : LocallyDiscrete B}

/-- Pull a module along a base arrow, using the specified map on scalars. -/
abbrev reindex (f : X ⟶ Y) : Mod (F.obj X) (A.obj X).X ⥤ Mod (F.obj Y) (A.obj Y).X :=
  letI : IsMonHom (N := (F.map f).toFunctor.obj (A.obj X).X) (A.map f).hom :=
    (A.map f).isMonHom_hom
  Mod.baseChange (F.map f).toFunctor (A.map f).hom

/-- The unit law for a specified representative of the identity. -/
@[reassoc] theorem map_id' (f : X ⟶ X) (h : f = 𝟙 X) :
    (A.map f).hom ≫ (F.mapId' f h).hom.toNatTrans.app (A.obj X).X = 𝟙 _ := by
  subst f
  rw [mapId'_eq_mapId, A.map_id]

/-- Composition with any specified representative of the composite. -/
@[reassoc] theorem map_comp' (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (w : f ≫ g = k) :
    (A.map k).hom ≫ (F.mapComp' f g k w).hom.toNatTrans.app (A.obj X).X =
      (A.map g).hom ≫ (F.map g).toFunctor.map (A.map f).hom := by
  subst k
  rw [mapComp'_eq_mapComp, A.map_comp]

variable [F.HasMonoidalComparisons]

/-- The unit of reindexing is induced by the unit on the underlying objects. -/
def reindexId (X : LocallyDiscrete B) : A.reindex (𝟙 X) ≅ 𝟭 _ := by
  let e : (F.map (𝟙 X)).toFunctor ≅ 𝟭 (F.obj X) := Cat.Hom.toNatIso (F.mapId X)
  letI : NatTrans.IsMonoidal e.hom := HasMonoidalComparisons.mapId (F := F) X
  letI : IsMonHom (N := (F.map (𝟙 X)).toFunctor.obj (A.obj X).X) (A.map (𝟙 X)).hom :=
    (A.map (𝟙 X)).isMonHom_hom
  exact Mod.baseChangeId (A.map (𝟙 X)).hom e (A.map_id X)

/-- The composition comparison is induced by that of the underlying objects. -/
def reindexComp (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (w : f ≫ g = k) :
    A.reindex k ≅ A.reindex f ⋙ A.reindex g := by
  let e : (F.map k).toFunctor ≅ (F.map f).toFunctor ⋙ (F.map g).toFunctor :=
    Cat.Hom.toNatIso (F.mapComp' f g k w)
  letI : NatTrans.IsMonoidal e.hom := by
    change NatTrans.IsMonoidal (F₂ := (F.map f).toFunctor ⋙ (F.map g).toFunctor)
      (F.mapComp' f g k w).hom.toNatTrans
    subst k
    rw [mapComp'_eq_mapComp]
    exact HasMonoidalComparisons.mapComp (F := F) f g
  letI : IsMonHom (N := (F.map f).toFunctor.obj (A.obj X).X) (A.map f).hom :=
    (A.map f).isMonHom_hom
  letI : IsMonHom (N := (F.map g).toFunctor.obj (A.obj Y).X) (A.map g).hom :=
    (A.map g).isMonHom_hom
  letI : IsMonHom (N := (F.map k).toFunctor.obj (A.obj X).X) (A.map k).hom :=
    (A.map k).isMonHom_hom
  exact Mod.baseChangeComp (A.map f).hom (A.map g).hom (A.map k).hom e (A.map_comp' f g k w)

@[simp] theorem reindexId_hom_app_hom (M : Mod (F.obj X) (A.obj X).X) :
    ((A.reindexId X).hom.app M).hom = (F.mapId X).hom.toNatTrans.app M.X := by
  unfold reindexId
  erw [Mod.baseChangeId_hom_app_hom]
  rfl

@[simp] theorem reindexId_inv_app_hom (M : Mod (F.obj X) (A.obj X).X) :
    ((A.reindexId X).inv.app M).hom = (F.mapId X).inv.toNatTrans.app M.X := by
  unfold reindexId
  erw [Mod.baseChangeId_inv_app_hom]
  rfl

@[simp] theorem reindexComp_hom_app_hom (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (w : f ≫ g = k) (M : Mod (F.obj X) (A.obj X).X) :
    ((A.reindexComp f g k w).hom.app M).hom = (F.mapComp' f g k w).hom.toNatTrans.app M.X := by
  unfold reindexComp
  erw [Mod.baseChangeComp_hom_app_hom]
  rfl

@[simp] theorem reindexComp_inv_app_hom (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (w : f ≫ g = k) (M : Mod (F.obj X) (A.obj X).X) :
    ((A.reindexComp f g k w).inv.app M).hom = (F.mapComp' f g k w).inv.toNatTrans.app M.X := by
  unfold reindexComp
  erw [Mod.baseChangeComp_inv_app_hom]
  rfl

/-- The pseudofunctor of modules over the given family. Its fibres and
transition functors reduce to internal modules and restriction of scalars. -/
@[expose] def modules : LocallyDiscrete B ⥤ᵖ Cat.{v, max u v} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun X ↦ Cat.of (Mod (F.obj (.mk X)) (A.obj (.mk X)).X))
    (fun f ↦ A.reindex f.toLoc) (fun X ↦ A.reindexId (.mk X))
    (fun f g k w ↦ A.reindexComp f.toLoc g.toLoc k.toLoc (by rw [← Quiver.Hom.comp_toLoc, w]))
    (fun f g h fg gh fgh hfg hgh hfgh M ↦ by
      apply Mod.hom_ext
      erw [Mod.comp_hom, Mod.comp_hom, reindexComp_hom_app_hom, reindexComp_hom_app_hom,
        reindexComp_hom_app_hom]
      change _ ≫ (F.map h.toLoc).toFunctor.map ((A.reindexComp _ _ _ _).hom.app M).hom = _
      rw [reindexComp_hom_app_hom]
      exact F.compIso_hom_comp_map_compIso_hom f g h fg gh fgh hfg hgh hfgh M.X)
    (fun f M ↦ by
      apply Mod.hom_ext
      erw [Mod.comp_hom, reindexComp_hom_app_hom, Mod.id_hom]
      change (F.compIso (𝟙 _) f f (Category.id_comp f) M.X).hom ≫
        (F.map f.toLoc).toFunctor.map ((A.reindexId _).hom.app M).hom = 𝟙 _
      rw [reindexId_hom_app_hom]
      have h := F.mapComp'_hom_app_comp_map_mapId'_hom_app (𝟙 _) rfl f.toLoc M.X
      rw [mapId'_eq_mapId] at h
      exact h)
    (fun f M ↦ by
      apply Mod.hom_ext
      erw [Mod.comp_hom, reindexComp_hom_app_hom, reindexId_hom_app_hom, Mod.id_hom]
      have h := F.mapComp'_hom_app_comp_mapId'_hom_app (𝟙 _) rfl f.toLoc M.X
      rw [mapId'_eq_mapId] at h
      exact h)

/-- The fibre is the category of all internal left modules. -/
@[simp] theorem modules_obj (X : LocallyDiscrete B) :
    A.modules.obj X = Cat.of (Mod (F.obj X) (A.obj X).X) := by rfl

/-- Arrows act by the specified change of scalars. -/
@[simp] theorem modules_map_toFunctor (f : X ⟶ Y) :
    (A.modules.map f).toFunctor = A.reindex f := by rfl

@[simp] theorem modules_mapId_hom_app_hom (M : Mod (F.obj X) (A.obj X).X) :
    ((A.modules.mapId X).hom.toNatTrans.app M).hom = (F.mapId X).hom.toNatTrans.app M.X :=
  A.reindexId_hom_app_hom M

@[simp] theorem modules_mapId_inv_app_hom (M : Mod (F.obj X) (A.obj X).X) :
    ((A.modules.mapId X).inv.toNatTrans.app M).hom = (F.mapId X).inv.toNatTrans.app M.X :=
  A.reindexId_inv_app_hom M

/-- The composition comparison at a specified representative is ordinary module reindexing. -/
theorem modules_compIso_eq {x y z : B} (f : x ⟶ y) (g : y ⟶ z)
    (k : x ⟶ z) (w : f ≫ g = k) (M : Mod (F.obj (.mk x)) (A.obj (.mk x)).X) :
    (A.modules.compIso f g k w M).hom =
      (A.reindexComp f.toLoc g.toLoc k.toLoc (by rw [← Quiver.Hom.comp_toLoc, w])).hom.app M := by
  subst k
  erw [compIso_hom, mapComp'_eq_mapComp]
  rfl

@[simp] theorem modules_mapComp_hom_app_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Mod (F.obj X) (A.obj X).X) :
    ((A.modules.mapComp f g).hom.toNatTrans.app M).hom =
      (F.mapComp f g).hom.toNatTrans.app M.X := by
  have t := A.reindexComp_hom_app_hom f g (f ≫ g) rfl M
  rw [mapComp'_eq_mapComp] at t
  exact t

@[simp] theorem modules_mapComp_inv_app_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Mod (F.obj X) (A.obj X).X) :
    ((A.modules.mapComp f g).inv.toNatTrans.app M).hom =
      (F.mapComp f g).inv.toNatTrans.app M.X := by
  have t := A.reindexComp_inv_app_hom f g (f ≫ g) rfl M
  rw [mapComp'_eq_mapComp] at t
  exact t

section Forget

open scoped Pseudofunctor.StrongTrans

-- The two pseudofunctors must take values in the same universe of categories.
variable {P : LocallyDiscrete B ⥤ᵖ Cat.{v, max u v}}
    [∀ X, MonoidalCategory (P.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (P.map f).toFunctor.LaxMonoidal] [P.HasMonoidalComparisons]
    (D : MonoidFamily P)

/-- Forgetting actions commutes with all transitions and their comparisons.
For fibres in `Cat.{v, v+1}` the universe parameters can be supplied as
`MonoidFamily.forget.{v+1, v} D`. -/
def forget : D.modules ⟶ P :=
  StrongTrans.ofComponents (F := D.modules) (H := P) (fun X ↦ Mod.forget (D.obj X).X)
    (fun _ ↦ Iso.refl _)
    (fun _ M ↦ (Category.id_comp _).trans (D.modules_mapId_hom_app_hom M).symm)
    (fun f g M ↦ Category.comp_eq_comp_comp_of_eq_id rfl rfl
      ((P.map g).toFunctor.map_id _) (D.modules_mapComp_hom_app_hom f g M))

@[simp] theorem forget_app_toFunctor (X : LocallyDiscrete B) :
    (D.forget.app X).toFunctor = Mod.forget (D.obj X).X := by rfl

@[simp] theorem forget_naturality_hom_app (f : X ⟶ Y) (M : Mod (P.obj X) (D.obj X).X) :
    (D.forget.naturality f).hom.toNatTrans.app M =
      eqToHom (by
        rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor,
          forget_app_toFunctor, forget_app_toFunctor]
        rfl) := by
  unfold forget
  rfl

@[simp] theorem forget_naturality_inv_app (f : X ⟶ Y) (M : Mod (P.obj X) (D.obj X).X) :
    (D.forget.naturality f).inv.toNatTrans.app M =
      eqToHom (by
        rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor,
          forget_app_toFunctor, forget_app_toFunctor]
        rfl) := by
  unfold forget
  rfl

end Forget

section Opposite

open Opposite

variable {C : Type*} [Category* C] {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u}}
    [∀ X, MonoidalCategory (P.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (P.map f).toFunctor.LaxMonoidal]

/-- Specify a contravariant family by equations indexed by the original category. -/
@[expose] def ofOp (A : ∀ X : C, Mon (P.obj (.mk (op X))))
    (t : ∀ {X Y : C} (f : X ⟶ Y), A X ⟶ (P.map f.op.toLoc).toFunctor.mapMon.obj (A Y))
    (hid : ∀ X, (t (𝟙 X)).hom ≫ (P.mapId (.mk (op X))).hom.toNatTrans.app (A X).X = 𝟙 _)
    (hc : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), (t (f ≫ g)).hom ≫
      (P.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app (A Z).X =
        (t f).hom ≫ (P.map f.op.toLoc).toFunctor.map (t g).hom) :
    MonoidFamily P where
  obj X := A X.as.unop
  map f := t f.as.unop
  map_id X := hid X.as.unop
  map_comp f g := hc g.as.unop f.as.unop

@[simp] theorem ofOp_obj (A : ∀ X : C, Mon (P.obj (.mk (op X))))
    (t : ∀ {X Y : C} (f : X ⟶ Y), A X ⟶ (P.map f.op.toLoc).toFunctor.mapMon.obj (A Y))
    (hid : _) (hc : _) (X : LocallyDiscrete Cᵒᵖ) :
    (ofOp A t hid hc).obj X = A X.as.unop := rfl

@[simp] theorem ofOp_map (A : ∀ X : C, Mon (P.obj (.mk (op X))))
    (t : ∀ {X Y : C} (f : X ⟶ Y), A X ⟶ (P.map f.op.toLoc).toFunctor.mapMon.obj (A Y))
    (hid : _) (hc : _) {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    (ofOp A t hid hc).map f = t f.as.unop := rfl

end Opposite

section Precomposition

variable {C D : Type*} [Category* C] [Category* D]
variable {F : LocallyDiscrete B ⥤ᵖ Cat}
    [∀ X, MonoidalCategory (F.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.LaxMonoidal]

variable {S : C ⥤ B} (A : MonoidFamily (S.toPseudofunctor.comp F)) (P : D ⥤ C)

/-- Restrict scalars by evaluating the original family on the image diagram. -/
@[expose, simps obj map] def precomp : MonoidFamily ((P ⋙ S).toPseudofunctor.comp F) where
  obj X := A.obj (P.toPseudofunctor.obj X)
  map f := A.map (P.toPseudofunctor.map f)
  map_id X := by
    rw [toPseudofunctor_comp_comp_mapId, comp_mapId_eq_mapId']
    exact A.map_id' _ _
  map_comp f g := by
    rw [toPseudofunctor_comp_comp_mapComp, comp_mapComp_eq_mapComp']
    exact A.map_comp' _ _ _ _

local notation "H" => S.toPseudofunctor.comp F

/-- Restricting the indexing diagram preserves the monoidal comparison
maps, even when the transition functors are only lax monoidal. -/
instance [(S.toPseudofunctor.comp F).HasMonoidalComparisons] :
    ((P ⋙ S).toPseudofunctor.comp F).HasMonoidalComparisons where
  mapId X := by
    have h {U : LocallyDiscrete C} (f : U ⟶ U) (hf : f = 𝟙 U) :
        NatTrans.IsMonoidal (F₂ := 𝟭 ((H).obj U)) ((H).mapId' f hf).hom.toNatTrans := by
      subst f
      rw [mapId'_eq_mapId]
      exact HasMonoidalComparisons.mapId (F := H) U
    rw [toPseudofunctor_comp_comp_mapId, comp_mapId_eq_mapId']
    exact h _ _
  mapComp f g := by
    have h {U V W : LocallyDiscrete C} (a : U ⟶ V) (b : V ⟶ W) (c : U ⟶ W)
        (hc : a ≫ b = c) : NatTrans.IsMonoidal
          (F₂ := ((H).map a).toFunctor ⋙ ((H).map b).toFunctor)
          ((H).mapComp' a b c hc).hom.toNatTrans := by
      subst c
      rw [mapComp'_eq_mapComp]
      exact HasMonoidalComparisons.mapComp (F := H) a b
    rw [toPseudofunctor_comp_comp_mapComp, comp_mapComp_eq_mapComp']
    exact h _ _ _ _

end Precomposition

end MonoidFamily

end CategoryTheory.Pseudofunctor
