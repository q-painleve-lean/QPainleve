/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.LineRepresentation.Functor
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.LineRepresentation.Criterion

/-! # The affine groupoid of derived line representations -/

public noncomputable section

open CategoryTheory TauCeti ModuleCat

universe u v w w'

namespace DerivedCategory

variable (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
    (j : ℤ)

local notation "F" => ModuleCat.restrictScalars (algebraMap R A)
local notation "Lines" => Core (ObjectProperty.FullSubcategory (invertibleModules R))
local notation "Pairs" => Discrete (A →ₐ[R] R) × Lines

/-- The intrinsic property of a derived module whose restriction to
the base is a perfect complex of rank one concentrated in degree `j`. -/
def lineRepresentationProperty : ObjectProperty (Core (DerivedCategory (ModuleCat.{u} A))) :=
  (singleDegreeProperty R j 1).inverseImage (Core.inclusion _ ⋙ (F).mapDerivedCategory)

theorem lineRepresentationProperty_iff (K : Core (DerivedCategory (ModuleCat.{u} A))) :
    lineRepresentationProperty R A j K ↔
      singleDegreeProperty R j 1 ((F).mapDerivedCategory.obj K.of) := by rfl

instance : (lineRepresentationProperty R A j).IsClosedUnderIsomorphisms := by
  unfold lineRepresentationProperty
  infer_instance

/-- Essential image of the character and line construction in degree `j`. -/
theorem lineRepresentation_single_essImage :
    (lineRepresentation R A ⋙ (singleFunctor _ j).core).essImage =
      lineRepresentationProperty R A j := by
  ext K
  rw [lineRepresentationProperty_iff, singleDegreeProperty_one_restrictScalars_iff]
  constructor
  · rintro ⟨p, ⟨e⟩⟩
    exact ⟨_, (lineRepresentation_essImage_iff R A _).mp
      ((lineRepresentation R A).obj_mem_essImage p), ⟨e.inv.iso⟩⟩
  rintro ⟨M, hM, ⟨e⟩⟩
  obtain ⟨p, ⟨a⟩⟩ := (lineRepresentation_essImage_iff R A ⟨M⟩).mpr hM
  exact ⟨p, ⟨Core.isoMk ((singleFunctor _ j).mapIso a.hom.iso ≪≫ e.symm)⟩⟩

/-- The groupoid of derived line representations is the product of
the discrete character set and the groupoid of invertible modules. -/
def lineRepresentationEquiv :
    Pairs ≌ (lineRepresentationProperty R A j).FullSubcategory :=
  (lineRepresentation R A ⋙ (singleFunctor _ j).core).toEssImage.asEquivalence.trans
    (ObjectProperty.fullSubcategoryCongr (lineRepresentation_single_essImage R A j))

@[simp] theorem lineRepresentationEquiv_functor_obj_obj (p : Pairs) :
    ((lineRepresentationEquiv R A j).functor.obj p).obj =
      (singleFunctor _ j).core.obj ((lineRepresentation R A).obj p) := by rfl

@[simp] theorem lineRepresentationEquiv_functor_map_hom {p q : Pairs} (a : p ⟶ q) :
    ((lineRepresentationEquiv R A j).functor.map a).hom =
      eqToHom (lineRepresentationEquiv_functor_obj_obj R A j p) ≫
        (singleFunctor _ j).core.map ((lineRepresentation R A).map a) ≫
          eqToHom (lineRepresentationEquiv_functor_obj_obj R A j q).symm := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

local notation "D" => ObjectProperty.FullSubcategory (lineRepresentationProperty R A j)
local notation "E" => lineRepresentationEquiv R A j
local notation "H" => homologyFunctor (ModuleCat A) j

/-- Homology recovers the original algebra representation, naturally
in the derived object. -/
def lineRepresentationEquivHomologyIso :
    (E).inverse ⋙ lineRepresentation R A ≅
      (lineRepresentationProperty R A j).ι ⋙ (H).core :=
  Functor.isoWhiskerLeft ((E).inverse ⋙ lineRepresentation R A)
    (singleFunctorCompHomologyFunctorIso _ j).symm.core ≪≫
    Functor.isoWhiskerRight (E).counitIso ((lineRepresentationProperty R A j).ι ⋙ (H).core)

@[simp] theorem lineRepresentationEquivHomologyIso_hom_app_iso (K : D) :
    let p := (E).inverse.obj K
    ((lineRepresentationEquivHomologyIso R A j).hom.app K).iso =
      ((singleFunctorCompHomologyFunctorIso _ j).app
        ((lineRepresentation R A).obj p).of).symm ≪≫
      (H).mapIso (eqToIso (congrArg Core.of
        (lineRepresentationEquiv_functor_obj_obj R A j p)).symm ≪≫
          ((E).counitIso.hom.app K).hom.iso) := by
  intro p
  apply Iso.ext
  rw [Iso.trans_hom, Functor.mapIso_hom, Iso.trans_hom, eqToIso.hom]
  erw [eqToHom_refl, Category.id_comp]
  rfl

@[simp] theorem lineRepresentationEquivHomologyIso_inv_app_iso (K : D) :
    let p := (E).inverse.obj K
    ((lineRepresentationEquivHomologyIso R A j).inv.app K).iso =
      (H).mapIso (((E).counitIso.inv.app K).hom.iso ≪≫ eqToIso (congrArg Core.of
        (lineRepresentationEquiv_functor_obj_obj R A j p))) ≪≫
      (singleFunctorCompHomologyFunctorIso _ j).app
        ((lineRepresentation R A).obj p).of := by
  intro p
  apply Iso.ext
  rw [Iso.trans_hom, Functor.mapIso_hom, Iso.trans_hom, eqToIso.hom]
  erw [eqToHom_refl, Category.comp_id]
  rfl

end DerivedCategory
