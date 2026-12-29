/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.ComapTensor
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Comap
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Image
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Tensor.Basic
public import QPainleve.CategoryTheory.Monoidal.Mod.MapTensor

/-! # Tensoring labelled modules under monoidal base change -/

public noncomputable section

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal
open CategoryTheory.Mod.Labelled
open scoped CategoryTheory.Obj

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [HasImages C] [HasImages D] (F : C ⥤ D)
    [F.Monoidal] [F.PreservesImageSubobjects] {A : C} [MonObj A] {I G : Type*}
    (L : C) [(tensorRight (F.obj L)).PreservesImageSubobjects]

local notation "T" => tensorBy (I := I) (G := G) (A := A)
local notation "P" => F.mapLabelled (I := I) (G := G) (A := A)

/-- The tensorator carries each labelled step to the corresponding step of the image. -/
def mapLabelledTensorIso : P ⋙ tensorBy (F.obj L) ≅ T L ⋙ F.mapLabelled := by
  refine NatIso.ofComponents (fun M ↦ (Groupoid.isoEquivHom _ _).symm
    ⟨F.mapModTensorIso M.W L, fun i k ↦ ?_⟩) ?_
  · have he : (Mod.forget (F.obj A)).mapIso (F.mapModTensorIso M.W L) =
        (Monoidal.commTensorRight F L).app M.W.X := Iso.ext (F.mapModTensorIso_hom_hom M.W L)
    erw [he]
    let V := (M.step i k).arrow
    change Subobject.mapIsoToOrderIso ((Monoidal.commTensorRight F L).app M.W.X)
      (imageSubobject ((tensorRight (F.obj L)).map (imageSubobject (F.map V)).arrow)) =
        imageSubobject (F.map (imageSubobject ((tensorRight L).map V)).arrow)
    rw [PreservesImageSubobjects.map_image_arrow, PreservesImageSubobjects.map_image_arrow]
    exact Subobject.map_imageSubobject_of_natIso (Monoidal.commTensorRight F L) (M.step i k).arrow
  · intro M N a
    apply Mod.Labelled.hom_ext
    apply Iso.ext
    apply Mod.hom_ext
    erw [Mod.comp_hom', Mod.comp_hom', mapModTensorIso_hom_hom, mapModTensorIso_hom_hom]
    exact μ_natural_left F a.iso.hom.hom L

@[simp] theorem mapLabelledTensorIso_hom_app_iso_hom_hom (M : Mod.Labelled I G A) :
    ((F.mapLabelledTensorIso L).hom.app M).iso.hom.hom = μ F M.W.X L :=
  F.mapModTensorIso_hom_hom M.W L

@[simp] theorem mapLabelledTensorIso_inv_app_iso_hom_hom (M : Mod.Labelled I G A) :
    ((F.mapLabelledTensorIso L).inv.app M).iso.hom.hom = OplaxMonoidal.δ F M.W.X L :=
  F.mapModTensorIso_inv_hom M.W L

/-- The comparison is natural in isomorphisms of the tensor factor. -/
@[reassoc] theorem mapLabelledTensorIso_naturality {K : C}
    [(tensorRight (F.obj K)).PreservesImageSubobjects] (e : L ≅ K) (M : Mod.Labelled I G A) :
    (tensorByIso (F.mapIso e)).hom.app ((P).obj M) ≫ (F.mapLabelledTensorIso K).hom.app M =
      (F.mapLabelledTensorIso L).hom.app M ≫ (P).map ((tensorByIso e).hom.app M) := by
  apply Mod.Labelled.hom_ext
  apply Iso.ext
  apply Mod.hom_ext
  erw [Mod.comp_hom', Mod.comp_hom', mapLabelledTensorIso_hom_app_iso_hom_hom,
    mapLabelledTensorIso_hom_app_iso_hom_hom, tensorByIso_hom_app_iso, mapLabelled_map_iso,
    tensorByIso_hom_app_iso]
  exact μ_natural_right F M.W.X e.hom

end CategoryTheory.Functor

namespace CategoryTheory.Mod.Labelled

variable {C : Type*} [Category* C] [MonoidalCategory C] [HasImages C]
    {A B : C} [MonObj A] [MonObj B] {I G : Type*} (f : B ⟶ A) [IsMonHom f] (L : C)

/-- Restricting scalars commutes with tensoring on the right, by the identity on each step. -/
def restrictTensorIso :
    restrict (I := I) (G := G) f ⋙ tensorBy L ≅ tensorBy L ⋙ restrict f := by
  refine NatIso.ofComponents (fun M ↦ (Groupoid.isoEquivHom _ _).symm
    ⟨Mod.comapTensorIso f L M.W, fun i k ↦ ?_⟩) ?_
  · have he : (Mod.forget B).mapIso (Mod.comapTensorIso f L M.W) =
        Iso.refl (M.W.X ⊗ L) := by
      apply Iso.ext
      exact Mod.comapTensorIso_hom_hom f L M.W
    erw [he]
    exact Subobject.map_id (((tensorBy L).obj M).step i k)
  · intro M N a
    apply hom_ext
    apply Iso.ext
    apply Mod.hom_ext
    change a.iso.hom.hom ▷ L ≫ (Mod.comapTensorIso f L N.W).hom.hom =
      (Mod.comapTensorIso f L M.W).hom.hom ≫ a.iso.hom.hom ▷ L
    erw [Mod.comapTensorIso_hom_hom, Mod.comapTensorIso_hom_hom, Category.comp_id, Category.id_comp]

@[simp] theorem restrictTensorIso_hom_app_iso_hom_hom (M : Mod.Labelled I G A) :
    ((restrictTensorIso f L).hom.app M).iso.hom.hom = 𝟙 (M.W.X ⊗ L) :=
  Mod.comapTensorIso_hom_hom f L M.W

@[simp] theorem restrictTensorIso_inv_app_iso_hom_hom (M : Mod.Labelled I G A) :
    ((restrictTensorIso f L).inv.app M).iso.hom.hom = 𝟙 (M.W.X ⊗ L) :=
  Mod.comapTensorIso_inv_hom f L M.W

end CategoryTheory.Mod.Labelled

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [HasImages C] [HasImages D] (F : C ⥤ D)
    [F.Monoidal] [F.PreservesImageSubobjects] {A : C} [MonObj A] {I G : Type*}
    {B : D} [MonObj B] (f : B ⟶ F.obj A) [IsMonHom f]
    (L : C) [(tensorRight (F.obj L)).PreservesImageSubobjects]

local notation "Q" => F.mapLabelled (I := I) (G := G) (A := A) ⋙ restrict f

/-- Monoidal base change followed by restriction of scalars commutes with tensoring. -/
def mapLabelledRestrictTensorIso :
    (Q) ⋙ tensorBy (F.obj L) ≅ tensorBy L ⋙ (Q) := by
  let e := isoWhiskerLeft (F.mapLabelled (I := I) (G := G) (A := A))
    (restrictTensorIso f (F.obj L))
  let d := isoWhiskerRight (F.mapLabelledTensorIso (I := I) (G := G) L) (restrict f)
  exact e.trans d

@[simp] theorem mapLabelledRestrictTensorIso_hom_app_iso_hom_hom (M : Mod.Labelled I G A) :
    ((F.mapLabelledRestrictTensorIso f L).hom.app M).iso.hom.hom = μ F M.W.X L := by
  change ((restrictTensorIso f (F.obj L)).hom.app (F.mapLabelled.obj M)).iso.hom.hom ≫
    ((F.mapLabelledTensorIso L).hom.app M).iso.hom.hom = _
  erw [restrictTensorIso_hom_app_iso_hom_hom, Category.id_comp,
    mapLabelledTensorIso_hom_app_iso_hom_hom]

@[simp] theorem mapLabelledRestrictTensorIso_inv_app_iso_hom_hom (M : Mod.Labelled I G A) :
    ((F.mapLabelledRestrictTensorIso f L).inv.app M).iso.hom.hom = OplaxMonoidal.δ F M.W.X L := by
  change ((F.mapLabelledTensorIso L).inv.app M).iso.hom.hom ≫
    ((restrictTensorIso f (F.obj L)).inv.app (F.mapLabelled.obj M)).iso.hom.hom = _
  erw [restrictTensorIso_inv_app_iso_hom_hom, Category.comp_id,
    mapLabelledTensorIso_inv_app_iso_hom_hom]

/-- Naturality in the tensor factor after restricting scalars. -/
@[reassoc] theorem mapLabelledRestrictTensorIso_naturality {K : C}
    [(tensorRight (F.obj K)).PreservesImageSubobjects] (e : L ≅ K) (M : Mod.Labelled I G A) :
    (tensorByIso (F.mapIso e)).hom.app ((Q).obj M) ≫
      (F.mapLabelledRestrictTensorIso f K).hom.app M =
    (F.mapLabelledRestrictTensorIso f L).hom.app M ≫ (Q).map ((tensorByIso e).hom.app M) := by
  apply Mod.Labelled.hom_ext
  apply Iso.ext
  apply Mod.hom_ext
  have h := congrArg (fun g ↦ g.iso.hom.hom) (F.mapLabelledTensorIso_naturality L e M)
  simp only [Mod.Labelled.comp_iso, Iso.trans_hom, Mod.comp_hom'] at h ⊢
  erw [mapLabelledRestrictTensorIso_hom_app_iso_hom_hom,
    mapLabelledRestrictTensorIso_hom_app_iso_hom_hom]
  erw [mapLabelledTensorIso_hom_app_iso_hom_hom, mapLabelledTensorIso_hom_app_iso_hom_hom] at h
  erw [tensorByIso_hom_app_iso] at h
  erw [tensorByIso_hom_app_iso, Functor.comp_map, restrict_map_iso]
  exact h

end CategoryTheory.Functor
