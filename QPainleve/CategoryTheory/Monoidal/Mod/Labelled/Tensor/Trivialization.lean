/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.MapTensor
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Tensor.Basic
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Image

/-! # A trivialization of the tensor factor after transport -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {A : C} [MonObj A]
    {L : C} (e : F.obj L ≅ 𝟙_ D)

/-- A trivialization after applying the functor induces a linear
isomorphism for the transported algebra. -/
def mapModUntwist (M : Mod C A) :
    (F.mapMod A).obj (M.tensorLeft.obj L) ≅ (F.mapMod A).obj M :=
  (F.mapModTensorIso M L).symm ≪≫ ((F.mapMod A).obj M).tensorLeft.mapIso e ≪≫
    ((F.mapMod A).obj M).tensorLeftUnitIso

@[simp] theorem mapModUntwist_hom_hom (M : Mod C A) :
    (F.mapModUntwist e M).hom.hom =
      OplaxMonoidal.δ F M.X L ≫ F.obj M.X ◁ e.hom ≫ (ρ_ (F.obj M.X)).hom := by
  simp only [mapModUntwist, Iso.trans_hom, Iso.symm_hom, Mod.comp_hom', mapModTensorIso_inv_hom,
    Mod.tensorLeftUnitIso_hom_hom]
  rfl

open Limits

variable [HasImages C] [HasEqualizers C] [HasImages D] [HasEqualizers D] [Balanced D]
    [F.PreservesEpimorphisms]

/-- All image steps agree under the induced isomorphism. -/
theorem mapModUntwist_step (M : Mod C A) (U : Subobject M.X) :
    Subobject.mapIsoToOrderIso (id (α := F.obj (M.X ⊗ L) ≅ F.obj M.X)
      ((Mod.forget (F.obj A)).mapIso (F.mapModUntwist e M)))
      (imageSubobject (F.map (imageSubobject ((tensorRight L).map U.arrow)).arrow)) =
        imageSubobject (F.map U.arrow) := by
  rw [Functor.imageSubobject_map_imageSubobject_arrow]
  let d (N : C) : F.obj (N ⊗ L) ≅ F.obj N :=
    (Monoidal.μIso F N L).symm ≪≫ (tensorLeft (F.obj N)).mapIso e ≪≫ ρ_ _
  refine Subobject.map_imageSubobject_of_iso (d U) _ ?_
  dsimp only [_root_.id]
  erw [mapIso_hom, Mod.forget_map, mapModUntwist_hom_hom]
  change (OplaxMonoidal.δ F _ _ ≫ _ ◁ e.hom ≫ (ρ_ _).hom) ≫ F.map U.arrow =
    F.map (U.arrow ▷ L) ≫ _
  rw [Category.assoc, Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc,
    OplaxMonoidal.δ_natural_left_assoc]

/-- On the labelled groupoids a trivialized twist becomes isomorphic
to the untwisted module, including the prescribed steps. -/
def mapLabelledUntwist {I G : Type*} (M : Mod.Labelled I G A) :
    F.mapLabelled.obj ((Mod.Labelled.tensorBy L).obj M) ≅ F.mapLabelled.obj M :=
  (Groupoid.isoEquivHom _ _).symm ⟨F.mapModUntwist e M.W,
    fun i k ↦ F.mapModUntwist_step e M.W (M.step i k)⟩

@[simp] theorem mapLabelledUntwist_hom_iso {I G : Type*} (M : Mod.Labelled I G A) :
    (F.mapLabelledUntwist e M).hom.iso = F.mapModUntwist e M.W := by rfl

end CategoryTheory.Functor
