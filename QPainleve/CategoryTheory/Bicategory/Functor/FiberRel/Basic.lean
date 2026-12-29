/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import QPainleve.CategoryTheory.Quotient.Groupoid
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.EssSurj
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # Fibrewise quotients of pseudofunctors and their universal property -/

public noncomputable section

open CategoryTheory Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans
open Functor

universe v u

namespace CategoryTheory.Pseudofunctor

variable {B : Type*} [Category* B] (F : LocallyDiscrete B ⥤ᵖ Cat.{v, u})

/-- Fibrewise relations preserved by all transitions. -/
@[ext] structure FiberRel where
  /-- The pairs of arrows to be identified in a given fibre. -/
  rel (i : LocallyDiscrete B) : HomRel (F.obj i)
  /-- Every transition takes related arrows to related arrows. -/
  map {i j : LocallyDiscrete B} (f : i ⟶ j) {M N : F.obj i} {a b : M ⟶ N} :
    rel i a b → rel j ((F.map f).toFunctor.map a) ((F.map f).toFunctor.map b)

namespace FiberRel

variable {F} {D : LocallyDiscrete B ⥤ᵖ Cat.{v, u}} (R : FiberRel F) {i j k : LocallyDiscrete B}

local notation "Q" i:arg => Quotient.functor (R.rel i)

/-- The transition functor on the quotients. -/
def transition (f : i ⟶ j) : Quotient (R.rel i) ⥤ Quotient (R.rel j) :=
  Quotient.lift _ ((F.map f).toFunctor ⋙ Q j) fun _ _ _ _ h ↦
    Quotient.sound _ (R.map f h)

@[simp] theorem transition_obj (f : i ⟶ j) (M : F.obj i) :
    (R.transition f).obj ((Q i).obj M) = (Q j).obj ((F.map f).toFunctor.obj M) := by rfl

@[simp] theorem transition_map (f : i ⟶ j) {M N : F.obj i} (a : M ⟶ N) :
    (R.transition f).map ((Q i).map a) =
      eqToHom (R.transition_obj f M) ≫ (Q j).map ((F.map f).toFunctor.map a) ≫
        eqToHom (R.transition_obj f N).symm := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The extension along the quotient functors with strict transition squares. -/
private def extension : F.EssSurjExtension :=
  EssSurjExtension.ofStrict
    (fun i ↦ Cat.of (Quotient (R.rel (.mk i))))
    (fun i ↦ Q (.mk i)) (fun i ↦ Quotient.essSurj_functor (R.rel (.mk i)))
    (fun ⦃_ _⦄ f ↦ R.transition f.toLoc)
    (fun i ↦ Quotient.natIsoLift _ (isoWhiskerRight (Cat.Hom.toNatIso (F.mapId (.mk i))) (Q _)))
    (fun ⦃_ _ _⦄ f g h w ↦ Quotient.natIsoLift _ (isoWhiskerRight (Cat.Hom.toNatIso
      (F.mapComp' f.toLoc g.toLoc h.toLoc (congrArg Quiver.Hom.toLoc w))) (Q _)))
    (fun ⦃_ _⦄ _ _ ↦ rfl) (fun ⦃_ _⦄ _ ⦃_ _⦄ _ ↦ HEq.rfl)
    (fun i _ ↦ by erw [mapId'_eq_mapId]; rfl)
    (fun ⦃_ _ _⦄ _ _ _ _ _ ↦ HEq.rfl)

/-- Quotient all fibres, inheriting both comparison maps from the given pseudofunctor. -/
def quotient : LocallyDiscrete B ⥤ᵖ Cat.{v, u} :=
  R.extension.pseudofunctor

@[simp] theorem quotient_obj (i : LocallyDiscrete B) :
    R.quotient.obj i = Cat.of (Quotient (R.rel i)) := by rfl

theorem quotient_map_toFunctor (f : i ⟶ j) :
    (R.quotient.map f).toFunctor =
      (eqToHom (R.quotient_obj i)).toFunctor ⋙ R.transition f ⋙
        (eqToHom (R.quotient_obj j).symm).toFunctor := by
  erw [eqToHom_refl, eqToHom_refl]
  rfl

/-- The projections commute with reindexing on the nose. -/
def projection : F ⟶ R.quotient :=
  R.extension.strongTrans

local notation "P" i:arg => Cat.Hom.toFunctor (R.projection.app i)

theorem projection_app_toFunctor (i : LocallyDiscrete B) :
    P i = Q i ⋙ (eqToHom (R.quotient_obj i).symm).toFunctor := by
  erw [eqToHom_refl]
  rfl

instance (i : LocallyDiscrete B) : (P i).Full :=
  inferInstanceAs (Q i).Full

instance (i : LocallyDiscrete B) : (P i).EssSurj :=
  inferInstanceAs (Q i).EssSurj

instance (i : LocallyDiscrete B) [(Q i).ReflectsIsomorphisms] :
    (P i).ReflectsIsomorphisms :=
  inferInstanceAs (Q i).ReflectsIsomorphisms

theorem projection_app_map_eq_iff [Congruence (R.rel i)] {M N : F.obj i} (a b : M ⟶ N) :
    (P i).map a = (P i).map b ↔ R.rel i a b :=
  Quotient.functor_map_eq_iff (R.rel i) a b

theorem ker_projection_app_mapAut (i : LocallyDiscrete B) (M : F.obj i) :
    ((P i).mapAut M).ker = ((Q i).mapAut M).ker := by rfl

@[simp] theorem quotient_map_obj (f : i ⟶ j) (M : F.obj i) :
    (R.quotient.map f).toFunctor.obj ((P i).obj M) = (P j).obj ((F.map f).toFunctor.obj M) := by rfl

@[simp] theorem quotient_map_map (f : i ⟶ j) {M N : F.obj i} (a : M ⟶ N) :
    (R.quotient.map f).toFunctor.map ((P i).map a) =
      eqToHom (R.quotient_map_obj f M) ≫ (P j).map ((F.map f).toFunctor.map a) ≫
        eqToHom (R.quotient_map_obj f N).symm := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

@[simp] theorem projection_naturality_hom_app (f : i ⟶ j) (M : F.obj i) :
    (R.projection.naturality f).hom.toNatTrans.app M = eqToHom (R.quotient_map_obj f M).symm :=
  by rfl

@[simp] theorem projection_naturality_inv_app (f : i ⟶ j) (M : F.obj i) :
    (R.projection.naturality f).inv.toNatTrans.app M = eqToHom (R.quotient_map_obj f M) := by rfl

@[simp] theorem quotient_mapId_hom_app (M : F.obj i) :
    (R.quotient.mapId i).hom.toNatTrans.app ((P i).obj M) =
      eqToHom (R.quotient_map_obj (𝟙 i) M) ≫ (P i).map ((F.mapId i).hom.toNatTrans.app M) := by
  erw [eqToHom_refl, Category.id_comp]
  rfl

@[simp] theorem quotient_mapId_inv_app (M : F.obj i) :
    (R.quotient.mapId i).inv.toNatTrans.app ((P i).obj M) =
      (P i).map ((F.mapId i).inv.toNatTrans.app M) ≫ eqToHom (R.quotient_map_obj (𝟙 i) M).symm := by
  erw [eqToHom_refl, Category.comp_id]
  rfl

@[simp] theorem quotient_mapComp_hom_app (f : i ⟶ j) (g : j ⟶ k) (M : F.obj i) :
    (R.quotient.mapComp f g).hom.toNatTrans.app ((P i).obj M) =
      eqToHom (by simp only [quotient_map_obj]) ≫
        (P k).map ((F.mapComp f g).hom.toNatTrans.app M) ≫
          eqToHom (by simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, quotient_map_obj]) := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [← F.mapComp'_eq_mapComp]
  rfl

@[simp] theorem quotient_mapComp_inv_app (f : i ⟶ j) (g : j ⟶ k) (M : F.obj i) :
    (R.quotient.mapComp f g).inv.toNatTrans.app ((P i).obj M) =
      eqToHom (by simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, quotient_map_obj]) ≫
        (P k).map ((F.mapComp f g).inv.toNatTrans.app M) ≫
          eqToHom (by simp only [quotient_map_obj]) := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [← F.mapComp'_eq_mapComp]
  rfl

instance (i : LocallyDiscrete B) [IsGroupoid (F.obj i)] : IsGroupoid (R.quotient.obj i) :=
  inferInstanceAs (IsGroupoid (Quotient (R.rel i)))

/-- A transformation is constant on related arrows in every fibre. -/
def Respects (η : F ⟶ D) : Prop :=
  ∀ i (X Y : F.obj i) (f g : X ⟶ Y), R.rel i f g →
    (η.app i).toFunctor.map f = (η.app i).toFunctor.map g

/-- Test respect for the relations on each pair of arrows. -/
theorem respects_iff (η : F ⟶ D) : R.Respects η ↔
    ∀ i (X Y : F.obj i) (f g : X ⟶ Y), R.rel i f g →
      (η.app i).toFunctor.map f = (η.app i).toFunctor.map g := Iff.rfl

theorem respects_projection : R.Respects R.projection :=
  fun i _ _ _ _ h ↦ Quotient.sound (R.rel i) h

variable (η : F ⟶ D) (h : R.Respects η)

/-- Factor a strong transformation by descending its naturality isomorphisms. -/
def lift : R.quotient ⟶ D :=
  R.extension.lift
    (fun i ↦ Quotient.lift _ (η.app i).toFunctor (h i))
    (fun ⦃_ _⦄ f ↦ Quotient.natIsoLift _ (Cat.Hom.toNatIso (η.naturality f)))
    ⟨η, fun _ ↦ Iso.refl _, fun ⦃_ _⦄ f M ↦ by
      erw [Functor.map_id, Functor.map_id, Category.id_comp, Category.id_comp, Category.comp_id]
      rfl⟩

@[simp↓] theorem projection_comp_naturality_hom_app (ψ : R.quotient ⟶ D) (f : i ⟶ j) (M : F.obj i) :
    ((R.projection ≫ ψ).naturality f).hom.toNatTrans.app M =
      eqToHom (congrArg (ψ.app j).toFunctor.obj (R.quotient_map_obj f M).symm) ≫
        (ψ.naturality f).hom.toNatTrans.app ((P i).obj M) := by
  rw [StrongTrans.comp_naturality_hom_app, projection_naturality_hom_app]
  erw [eqToHom_refl, eqToHom_refl, Functor.map_id]
  rfl

@[simp] theorem projection_lift : R.projection ≫ R.lift η h = η := by
  refine StrongTrans.ext (fun i ↦ rfl) fun {i j} f ↦ heq_of_eq ?_
  apply Iso.ext
  ext M
  rw [projection_comp_naturality_hom_app]
  erw [eqToHom_refl, Category.id_comp]
  rfl

theorem lift_app_toFunctor (i : LocallyDiscrete B) :
    ((R.lift η h).app i).toFunctor =
      (eqToHom (R.quotient_obj i)).toFunctor ⋙
        Quotient.lift _ (η.app i).toFunctor ((R.respects_iff η).mp h i) := by
  erw [eqToHom_refl]
  rfl

@[simp] theorem lift_obj (M : F.obj i) :
    ((R.lift η h).app i).toFunctor.obj ((P i).obj M) = (η.app i).toFunctor.obj M := by rfl

@[simp] theorem lift_map {M N : F.obj i} (a : M ⟶ N) :
    ((R.lift η h).app i).toFunctor.map ((P i).map a) =
      eqToHom (R.lift_obj η h M) ≫ (η.app i).toFunctor.map a ≫
        eqToHom (R.lift_obj η h N).symm := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

@[simp] theorem lift_naturality_hom_app (f : i ⟶ j) (M : F.obj i) :
    ((R.lift η h).naturality f).hom.toNatTrans.app ((P i).obj M) =
      eqToHom (by
        simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, quotient_map_obj, lift_obj]) ≫
        (η.naturality f).hom.toNatTrans.app M ≫
          eqToHom (by simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, lift_obj]) := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

@[simp] theorem lift_naturality_inv_app (f : i ⟶ j) (M : F.obj i) :
    ((R.lift η h).naturality f).inv.toNatTrans.app ((P i).obj M) =
      eqToHom (by simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, lift_obj]) ≫
        (η.naturality f).inv.toNatTrans.app M ≫
          eqToHom (by
            simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, quotient_map_obj, lift_obj]) := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

theorem respects_projection_comp (ψ : R.quotient ⟶ D) : R.Respects (R.projection ≫ ψ) :=
  fun i _ _ _ _ h ↦ congrArg (ψ.app i).toFunctor.map (R.respects_projection i _ _ _ _ h)

/-- Strict factorizations through the projection are unique. -/
theorem projection_comp_injective :
    Function.Injective (fun ψ : R.quotient ⟶ D ↦ R.projection ≫ ψ) := by
  intro ψ θ h
  have ha : ψ.app = θ.app := by
    funext i
    apply congrArg Functor.toCatHom
    exact Quotient.lift_unique' (R.rel i) _ _
      (congrArg (fun t ↦ (t.app i).toFunctor) h)
  cases ψ
  cases θ
  dsimp only at ha
  subst ha
  refine StrongTrans.ext (fun i ↦ rfl) fun {i j} f ↦ heq_of_eq ?_
  apply Iso.ext
  ext ⟨M⟩
  have aux : ∀ a b : F ⟶ D, a = b →
      HEq ((a.naturality f).hom.toNatTrans.app M) ((b.naturality f).hom.toNatTrans.app M) := by
    rintro a _ rfl
    rfl
  have he := aux _ _ h
  have e := eq_of_heq he
  rw [projection_comp_naturality_hom_app, projection_comp_naturality_hom_app] at e
  erw [eqToHom_refl, Category.id_comp, Category.id_comp] at e
  exact e

@[simp] theorem lift_projection_comp (ψ : R.quotient ⟶ D) (h : R.Respects (R.projection ≫ ψ)) :
    R.lift (R.projection ≫ ψ) h = ψ :=
  R.projection_comp_injective (R.projection_lift _ h)

variable (D)

/-- A modification is determined by its values on the original objects. -/
instance : (precomp D R.projection).Faithful where
  map_injective {α β} {m n} h := by
    ext i ⟨M⟩
    exact congrArg (fun t ↦ t.as.app i |>.toNatTrans.app M) h

/-- Descend modifications using the fact that their naturality squares
can be checked on representatives. -/
instance : (precomp D R.projection).Full where
  map_surjective {α β} m := by
    refine ⟨⟨⟨fun i ↦ (Quotient.natTransLift (R.rel i)
      (F := (α.app i).toFunctor) (G := (β.app i).toFunctor)
      (m.as.app i).toNatTrans).toCatHom₂, ?_⟩⟩, ?_⟩
    · intro i j f
      ext ⟨M⟩
      have e := StrongTrans.app_comp_naturalityObjIso_hom m f M
      simp only [StrongTrans.naturalityObjIso_hom] at e
      erw [projection_comp_naturality_hom_app R α, projection_comp_naturality_hom_app R β] at e
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp] at e
      exact e
    · ext i M
      rfl

variable {D}

/-- A strong transformation factors up to invertible modification precisely
when each component identifies related maps. -/
theorem mem_essImage_precomp_iff :
    (precomp D R.projection).essImage η ↔ R.Respects η := by
  constructor
  · rintro ⟨ψ, ⟨e⟩⟩ i X Y f g hfg
    let a := Cat.Hom.toNatIso (StrongTrans.isoApp e i)
    apply (cancel_epi (a.hom.app X)).mp
    rw [← a.hom.naturality, ← a.hom.naturality]
    exact congrArg (· ≫ a.hom.app Y) (R.respects_projection_comp ψ i X Y f g hfg)
  · intro h
    exact ⟨R.lift η h, ⟨eqToIso (R.projection_lift η h)⟩⟩

end FiberRel

end CategoryTheory.Pseudofunctor
