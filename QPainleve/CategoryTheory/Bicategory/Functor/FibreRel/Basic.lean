/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Quotient
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.Functor.Cat

/-! # Quotienting the arrows in the fibres of a pseudofunctor -/

public noncomputable section

open CategoryTheory Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans
open Functor

universe v u

namespace CategoryTheory.Pseudofunctor

variable {B : Type*} [Category* B] (F : LocallyDiscrete B ⥤ᵖ Cat.{v, u})

/-- Fibrewise relations preserved by all transitions. -/
structure FibreRel where
  /-- The pairs of arrows to be identified in a given fibre. -/
  rel (i : LocallyDiscrete B) : HomRel (F.obj i)
  /-- Every transition takes related arrows to related arrows. -/
  map {i j : LocallyDiscrete B} (f : i ⟶ j) {M N : F.obj i} {a b : M ⟶ N} :
    rel i a b → rel j ((F.map f).toFunctor.map a) ((F.map f).toFunctor.map b)

namespace FibreRel

variable {F} (R : FibreRel F) {i j k : LocallyDiscrete B}

local notation "Q" i:arg => Quotient.functor (R.rel i)

/-- The transition functor on the quotients. -/
@[expose] def transition (f : i ⟶ j) : Quotient (R.rel i) ⥤ Quotient (R.rel j) :=
  Quotient.lift _ ((F.map f).toFunctor ⋙ Q j) fun _ _ _ _ h ↦
    Quotient.sound _ (R.map f h)

@[simp] theorem transition_obj (f : i ⟶ j) (M : F.obj i) :
    (R.transition f).obj ((Q i).obj M) = (Q j).obj ((F.map f).toFunctor.obj M) := by rfl

@[simp] theorem transition_map (f : i ⟶ j) {M N : F.obj i} (a : M ⟶ N) :
    (R.transition f).map ((Q i).map a) = (Q j).map ((F.map f).toFunctor.map a) := by rfl

/-- Quotient all fibres, inheriting both comparison maps from the given pseudofunctor. -/
@[expose] def quotient : LocallyDiscrete B ⥤ᵖ Cat.{v, u} :=
  LocallyDiscrete.mkCatPseudofunctor (B₀ := B)
    (obj := fun i ↦ Cat.of (Quotient (R.rel (.mk i))))
    (fun f ↦ R.transition f.toLoc)
    (fun i ↦ Quotient.natIsoLift _ (isoWhiskerRight (Cat.Hom.toNatIso (F.mapId (.mk i))) (Q _)))
    (fun f g h w ↦ Quotient.natIsoLift _ (isoWhiskerRight (Cat.Hom.toNatIso
      (F.mapComp' f.toLoc g.toLoc h.toLoc (by rw [← Quiver.Hom.comp_toLoc, w]))) (Q _)))
    (fun f g h fg gh fgh hfg hgh hfgh M ↦ by
      have e := F.compIso_hom_comp_map_compIso_hom f g h fg gh fgh hfg hgh hfgh M.as
      exact congrArg (Q _).map e)
    (fun f M ↦ by
      have e := F.mapComp'_hom_app_comp_map_mapId'_hom_app (𝟙 _) rfl f.toLoc M.as
      rw [mapId'_eq_mapId] at e
      exact congrArg (Q _).map e)
    (fun f M ↦ by
      have e := F.mapComp'_hom_app_comp_mapId'_hom_app (𝟙 _) rfl f.toLoc M.as
      rw [mapId'_eq_mapId] at e
      exact congrArg (Q _).map e)

@[simp] theorem quotient_obj (i : LocallyDiscrete B) :
    R.quotient.obj i = Cat.of (Quotient (R.rel i)) := by rfl

@[simp] theorem quotient_map_toFunctor (f : i ⟶ j) :
    (R.quotient.map f).toFunctor = R.transition f := by rfl

@[simp] theorem quotient_mapId_hom_app (M : F.obj i) :
    (R.quotient.mapId i).hom.toNatTrans.app ((Q i).obj M) =
      (Q i).map ((F.mapId i).hom.toNatTrans.app M) := by rfl

@[simp] theorem quotient_mapId_inv_app (M : F.obj i) :
    (R.quotient.mapId i).inv.toNatTrans.app ((Q i).obj M) =
      (Q i).map ((F.mapId i).inv.toNatTrans.app M) := by rfl

@[simp] theorem quotient_mapComp_hom_app (f : i ⟶ j) (g : j ⟶ k) (M : F.obj i) :
    (R.quotient.mapComp f g).hom.toNatTrans.app ((Q i).obj M) =
      (Q k).map ((F.mapComp f g).hom.toNatTrans.app M) := by
  rw [← F.mapComp'_eq_mapComp]
  rfl

@[simp] theorem quotient_mapComp_inv_app (f : i ⟶ j) (g : j ⟶ k) (M : F.obj i) :
    (R.quotient.mapComp f g).inv.toNatTrans.app ((Q i).obj M) =
      (Q k).map ((F.mapComp f g).inv.toNatTrans.app M) := by
  rw [← F.mapComp'_eq_mapComp]
  rfl

/-- The projections commute with reindexing on the nose. -/
@[expose] def projection : F ⟶ R.quotient :=
  StrongTrans.ofComponents (fun i ↦ Q i) (fun _ ↦ Iso.refl _)
    (fun i M ↦ by erw [Iso.refl_hom, NatTrans.id_app, Category.id_comp, quotient_mapId_hom_app])
    (fun f g M ↦ by
      erw [Iso.refl_hom, NatTrans.id_app, Category.id_comp, quotient_mapComp_hom_app,
        Iso.refl_hom, NatTrans.id_app, Iso.refl_hom, NatTrans.id_app, Functor.map_id,
        Category.id_comp, Category.comp_id])

@[simp] theorem projection_app_toFunctor (i : LocallyDiscrete B) :
    (R.projection.app i).toFunctor = Q i := by rfl

@[simp] theorem projection_naturality_hom_app (f : i ⟶ j) (M : F.obj i) :
    (R.projection.naturality f).hom.toNatTrans.app M = 𝟙 _ := by rfl

@[simp] theorem projection_naturality_inv_app (f : i ⟶ j) (M : F.obj i) :
    (R.projection.naturality f).inv.toNatTrans.app M = 𝟙 _ := by rfl

instance [∀ i, IsGroupoid (F.obj i)] (i : LocallyDiscrete B) : IsGroupoid (R.quotient.obj i) where
  all_isIso := by
    rintro ⟨X⟩ ⟨Y⟩ f
    obtain ⟨a, rfl⟩ := (Q i).map_surjective (X := X) (Y := Y) f
    exact (Q i).map_isIso a

end FibreRel

end CategoryTheory.Pseudofunctor
