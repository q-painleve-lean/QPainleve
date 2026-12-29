/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.LineRepresentation.Presentation
public import TauCeti.CategoryTheory.Core
public import QPainleve.CategoryTheory.Functor.UncurryDiscrete

/-! # The groupoid of line representations of an algebra -/

public noncomputable section

open CategoryTheory TauCeti

universe u v

namespace ModuleCat

variable (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A]

local notation "Lines" => Core (ObjectProperty.FullSubcategory (invertibleModules R))

/-- Turn a line into a representation of an algebra by a character. -/
def lineRepresentation : Discrete (A →ₐ[R] R) × Lines ⥤ Core (ModuleCat.{u} A) :=
  Functor.uncurry.obj (Discrete.functor fun χ : A →ₐ[R] R ↦
    ((invertibleModules R).ι ⋙ restrictScalars (χ : A →+* R)).core)

@[simp] theorem lineRepresentation_obj_of (p : Discrete (A →ₐ[R] R) × Lines) :
    ((lineRepresentation R A).obj p).of =
      (restrictScalars (p.1.as : A →+* R)).obj p.2.of.obj := by rfl

@[simp] theorem lineRepresentation_map_iso_hom (χ : A →ₐ[R] R) {L N : Lines} (e : L ⟶ N) :
    ((lineRepresentation R A).map (X := (Discrete.mk χ, L)) (Y := (Discrete.mk χ, N))
      ⟨𝟙 _, e⟩).iso.hom = eqToHom (lineRepresentation_obj_of R A (Discrete.mk χ, L)) ≫
        (restrictScalars (χ : A →+* R)).map e.iso.hom.hom ≫
          eqToHom (lineRepresentation_obj_of R A (Discrete.mk χ, N)).symm := by
  simp only [lineRepresentation, Functor.uncurry_discrete_map]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

instance lineRepresentation_faithful : (lineRepresentation R A).Faithful := by
  unfold lineRepresentation
  infer_instance

instance lineRepresentation_full : (lineRepresentation R A).Full := by
  have (χ : A →ₐ[R] R) : (restrictScalars.{u} (χ : A →+* R)).Full :=
    χ.toRingHom.full_restrictScalars fun r ↦ ⟨algebraMap R A r, χ.commutes r⟩
  unfold lineRepresentation
  rw [Functor.full_uncurry_discrete_iff]
  exact fun χ ψ L N e ↦ eq_of_iso_restrictScalars_character χ ψ L.of.obj N.of.obj e.iso

/-- Essential image, computed without trivializing the line. -/
theorem lineRepresentation_essImage_iff (M : Core (ModuleCat.{u} A)) :
    (lineRepresentation R A).essImage M ↔
      Module.Invertible R ((restrictScalars (algebraMap R A)).obj M.of) := by
  constructor
  · rintro ⟨p, ⟨e⟩⟩
    have := invertible_restrictScalars_character p.1.as p.2.of.obj
    let a := (eqToIso (lineRepresentation_obj_of R A p)).symm ≪≫ e.hom.iso
    exact Module.Invertible.congr ((restrictScalars (algebraMap R A)).mapIso a).toLinearEquiv
  intro h
  let L : (invertibleModules R).FullSubcategory :=
    ⟨_, (invertibleModules_iff _ _).mpr h⟩
  let p : Discrete (A →ₐ[R] R) × Lines := (Discrete.mk (lineCharacter R M.of h), ⟨L⟩)
  exact ⟨p, ⟨Core.isoMk (eqToIso (lineRepresentation_obj_of R A p) ≪≫
    (lineCharacterIso R M.of h).symm)⟩⟩

/-- Restricting the representation back to the base recovers the
line, naturally in both inputs. -/
def lineRepresentationRestrictIso :
    lineRepresentation R A ⋙ (restrictScalars (algebraMap R A)).core ≅
      CategoryTheory.Prod.snd _ _ ⋙ (invertibleModules R).ι.core :=
  Functor.uncurryDiscreteCompIso _ _ _ fun χ ↦
    Functor.isoWhiskerLeft (invertibleModules R).ι.core (restrictScalarsCharacterIso R χ).core

@[simp] theorem lineRepresentationRestrictIso_hom_app_iso
    (p : Discrete (A →ₐ[R] R) × Lines) :
    ((lineRepresentationRestrictIso R A).hom.app p).iso =
      (restrictScalars (algebraMap R A)).mapIso (eqToIso (lineRepresentation_obj_of R A p)) ≪≫
        (restrictScalarsCharacterIso R p.1.as).app p.2.of.obj := by
  simp only [lineRepresentationRestrictIso, Functor.uncurryDiscreteCompIso_hom_app]
  erw [eqToIso_refl, Functor.mapIso_refl, Iso.refl_trans]
  rfl

@[simp] theorem lineRepresentationRestrictIso_inv_app_iso
    (p : Discrete (A →ₐ[R] R) × Lines) :
    ((lineRepresentationRestrictIso R A).inv.app p).iso =
      ((restrictScalarsCharacterIso R p.1.as).app p.2.of.obj).symm ≪≫
        (restrictScalars (algebraMap R A)).mapIso
          (eqToIso (lineRepresentation_obj_of R A p).symm) := by
  simp only [lineRepresentationRestrictIso, Functor.uncurryDiscreteCompIso_inv_app]
  erw [eqToIso_refl, Functor.mapIso_refl, Iso.trans_refl]
  rfl

end ModuleCat
