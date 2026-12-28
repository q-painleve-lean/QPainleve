/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Image
public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Basic
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Comap

/-!
# Pullback of labelled modules along monoid families

The comparison maps for the algebra need not be isomorphisms. All
subobjects are transported by images, without flatness assumptions.
-/

public noncomputable section

open CategoryTheory Bicategory Limits
open CategoryTheory.Mod (Labelled)
open scoped CategoryTheory.Obj

universe u v

namespace CategoryTheory.Pseudofunctor.MonoidFamily

variable {B : Type*} [Category* B] {F : LocallyDiscrete B ⥤ᵖ Cat.{v, u}}
    [∀ X, MonoidalCategory (F.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.LaxMonoidal]
    (A : MonoidFamily F) (I G : Type*) {X Y Z : LocallyDiscrete B}

section

variable [HasImages (F.obj Y)]

/-- Reindex modules and carry all labelled subobjects to pullback images. -/
@[expose] def labelledMap (f : X ⟶ Y) :
    Labelled I G (A.obj X).X ⥤ Labelled I G (A.obj Y).X :=
  letI : IsMonHom (N := (F.map f).toFunctor.obj (A.obj X).X) (A.map f).hom :=
    (A.map f).isMonHom_hom
  (F.map f).toFunctor.mapLabelled ⋙ Labelled.restrict (A.map f).hom

/-- Reindexing factors through images under the base functor and restriction of scalars. -/
theorem labelledMap_eq (f : X ⟶ Y) :
    A.labelledMap I G f =
      letI : IsMonHom (N := (F.map f).toFunctor.obj (A.obj X).X) (A.map f).hom :=
        (A.map f).isMonHom_hom
      (F.map f).toFunctor.mapLabelled ⋙ Labelled.restrict (A.map f).hom := by rfl

variable {I G}

@[simp] theorem labelledMap_obj_W (f : X ⟶ Y) (M : Labelled I G (A.obj X).X) :
    ((A.labelledMap I G f).obj M).W = (A.reindex f).obj M.W := by rfl

@[simp] theorem labelledMap_obj_step (f : X ⟶ Y) (M : Labelled I G (A.obj X).X) (i : I) (n : G) :
    ((A.labelledMap I G f).obj M).step i n =
      imageSubobject ((F.map f).toFunctor.map (M.step i n).arrow) := by rfl

@[simp] theorem labelledMap_map_iso (f : X ⟶ Y) {M N : Labelled I G (A.obj X).X} (g : M ⟶ N) :
    ((A.labelledMap I G f).map g).iso = (A.reindex f).mapIso g.iso := by rfl

end

variable [F.HasMonoidalComparisons]

section

variable {I G} [HasImages (F.obj X)]

private theorem id_step (M : Labelled I G (A.obj X).X) (i : I) (n : G) :
    Subobject.mapIsoToOrderIso ((Mod.forget _).mapIso ((A.reindexId X).app M.W))
      (((A.labelledMap I G (𝟙 X)).obj M).step i n) = M.step i n := by
  let e := Cat.Hom.toNatIso (F.mapId X)
  have he : (Mod.forget _).mapIso ((A.reindexId X).app M.W) = e.app M.W.X :=
    Iso.ext (A.reindexId_hom_app_hom M.W)
  rw [he, labelledMap_obj_step]
  refine (Subobject.map_imageSubobject_of_natIso e (M.step i n).arrow).trans ?_
  change Limits.imageSubobject (M.step i n).arrow = _
  rw [Limits.imageSubobject_mono, Subobject.mk_arrow]

variable (I G)

/-- The unit comparison of reindexing lifts to the labelled groupoids. -/
def labelledId (X : LocallyDiscrete B) [HasImages (F.obj X)] : A.labelledMap I G (𝟙 X) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M ↦ (Groupoid.isoEquivHom _ _).symm
    ⟨(A.reindexId X).app M.W, A.id_step M⟩)
    (fun f ↦ Labelled.Arrow.ext (Iso.ext ((A.reindexId X).hom.naturality f.iso.hom)))

variable {I G}

@[simp] theorem labelledId_hom_app_iso (M : Labelled I G (A.obj X).X) :
    ((A.labelledId I G X).hom.app M).iso = (A.reindexId X).app M.W := by rfl

@[simp] theorem labelledId_inv_app_iso (M : Labelled I G (A.obj X).X) :
    ((A.labelledId I G X).inv.app M).iso = ((A.reindexId X).app M.W).symm := by rfl

end

variable {I G} [HasImages (F.obj Y)] [HasImages (F.obj Z)]
    [HasEqualizers (F.obj Z)] [Balanced (F.obj Z)]

private theorem comp_step (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (w : f ≫ g = k) [∀ {M : F.obj X} (U : Subobject M),
      Epi ((F.map g).toFunctor.map (factorThruImageSubobject ((F.map f).toFunctor.map U.arrow)))]
    (M : Labelled I G (A.obj X).X) (i : I) (n : G) :
    Subobject.mapIsoToOrderIso ((Mod.forget _).mapIso ((A.reindexComp f g k w).app M.W))
      (((A.labelledMap I G k).obj M).step i n) =
        ((A.labelledMap I G g).obj ((A.labelledMap I G f).obj M)).step i n := by
  let e := Cat.Hom.toNatIso (F.mapComp' f g k w)
  have he : (Mod.forget _).mapIso ((A.reindexComp f g k w).app M.W) = e.app M.W.X :=
    Iso.ext (A.reindexComp_hom_app_hom f g k w M.W)
  rw [he, labelledMap_obj_step, labelledMap_obj_step, labelledMap_obj_step]
  exact (Subobject.mapIsoToOrderIso (e.app M.W.X)).eq_symm_apply.mp
    (Functor.imageSubobject_map_comp_of_iso e.symm (M.step i n).arrow).symm

variable (I G)

/-- The composition comparison lifts to all labelled steps. -/
def labelledComp (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (w : f ≫ g = k) [∀ {M : F.obj X} (U : Subobject M),
      Epi ((F.map g).toFunctor.map (factorThruImageSubobject ((F.map f).toFunctor.map U.arrow)))] :
    A.labelledMap I G k ≅ A.labelledMap I G f ⋙ A.labelledMap I G g :=
  NatIso.ofComponents (fun M ↦ (Groupoid.isoEquivHom _ _).symm
    ⟨(A.reindexComp f g k w).app M.W, A.comp_step f g k w M⟩)
    (fun t ↦ Labelled.Arrow.ext (Iso.ext ((A.reindexComp f g k w).hom.naturality t.iso.hom)))

variable {I G}

@[simp] theorem labelledComp_hom_app_iso (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (w : f ≫ g = k) [∀ {M : F.obj X} (U : Subobject M),
      Epi ((F.map g).toFunctor.map (factorThruImageSubobject ((F.map f).toFunctor.map U.arrow)))]
    (M : Labelled I G (A.obj X).X) :
    ((A.labelledComp I G f g k w).hom.app M).iso = (A.reindexComp f g k w).app M.W := by rfl

@[simp] theorem labelledComp_inv_app_iso (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (w : f ≫ g = k) [∀ {M : F.obj X} (U : Subobject M),
      Epi ((F.map g).toFunctor.map (factorThruImageSubobject ((F.map f).toFunctor.map U.arrow)))]
    (M : Labelled I G (A.obj X).X) :
    ((A.labelledComp I G f g k w).inv.app M).iso =
      ((A.reindexComp f g k w).app M.W).symm := by rfl

end CategoryTheory.Pseudofunctor.MonoidFamily
