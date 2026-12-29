/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.Functor.FiberRel.Basic

/-! # The universal property of a fibrewise quotient for strong transformations -/

public noncomputable section

open CategoryTheory Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe v u

namespace CategoryTheory.Pseudofunctor.FiberRel

variable {B : Type*} [Category* B] {F : LocallyDiscrete B ⥤ᵖ Cat.{v, u}}
    {D : LocallyDiscrete B ⥤ᵖ Cat.{v, u}} (R : FiberRel F)
    {i j : LocallyDiscrete B}

local notation "Q" i:arg => Quotient.functor (R.rel i)

/-- A transformation is constant on related arrows in every fibre. -/
def Respects (η : F ⟶ D) : Prop :=
  ∀ i (X Y : F.obj i) (f g : X ⟶ Y), R.rel i f g →
    (η.app i).toFunctor.map f = (η.app i).toFunctor.map g

/-- Test respect for the relations on each pair of arrows. -/
theorem respects_iff (η : F ⟶ D) : R.Respects η ↔
    ∀ i (X Y : F.obj i) (f g : X ⟶ Y), R.rel i f g →
      (η.app i).toFunctor.map f = (η.app i).toFunctor.map g := Iff.rfl

variable (η : F ⟶ D) (h : R.Respects η)

/-- Factor a strong transformation by descending its naturality isomorphisms. -/
def lift : R.quotient ⟶ D :=
  StrongTrans.ofComponents (fun i ↦ Quotient.lift _ (η.app i).toFunctor (h i))
    (fun f ↦ Quotient.natIsoLift _ (Cat.Hom.toNatIso (η.naturality f)))
    (fun i X ↦ by
      change (η.naturality (𝟙 i)).hom.toNatTrans.app X.as ≫
        (D.mapId i).hom.toNatTrans.app ((η.app i).toFunctor.obj X.as) =
          (η.app i).toFunctor.map ((F.mapId i).hom.toNatTrans.app X.as)
      rw [StrongTrans.naturality_id_hom_app, Category.assoc]
      erw [← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app, Category.comp_id])
    (fun f g X ↦ by
      obtain ⟨M⟩ := X
      erw [R.quotient_mapComp_hom_app f g M]
      change (η.naturality (f ≫ g)).hom.toNatTrans.app M ≫
        (D.mapComp f g).hom.toNatTrans.app ((η.app _).toFunctor.obj M) =
          (η.app _).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app M) ≫
            (η.naturality g).hom.toNatTrans.app ((F.map f).toFunctor.obj M) ≫
              (D.map g).toFunctor.map ((η.naturality f).hom.toNatTrans.app M)
      rw [StrongTrans.naturality_comp_hom_app, Category.assoc, Category.assoc, Category.assoc]
      erw [← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app, Category.comp_id])

@[simp] theorem projection_lift : R.projection ≫ R.lift η h = η := by
  refine StrongTrans.ext (fun i ↦ rfl) fun {i j} f ↦ heq_of_eq ?_
  apply Iso.ext
  ext M
  rw [StrongTrans.comp_naturality_hom_app, projection_naturality_hom_app]
  erw [Functor.map_id, Category.id_comp]
  rfl

@[simp] theorem lift_app_toFunctor (i : LocallyDiscrete B) :
    ((R.lift η h).app i).toFunctor =
      Quotient.lift _ (η.app i).toFunctor ((R.respects_iff η).mp h i) := by rfl

@[simp] theorem lift_naturality_hom_app (f : i ⟶ j) (M : F.obj i) :
    ((R.lift η h).naturality f).hom.toNatTrans.app ((Q i).obj M) =
      eqToHom (by rfl) ≫
        (η.naturality f).hom.toNatTrans.app M ≫
          eqToHom (by rfl) := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

@[simp] theorem lift_naturality_inv_app (f : i ⟶ j) (M : F.obj i) :
    ((R.lift η h).naturality f).inv.toNatTrans.app ((Q i).obj M) =
      eqToHom (by rfl) ≫
        (η.naturality f).inv.toNatTrans.app M ≫
          eqToHom (by rfl) := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

theorem respects_projection_comp (ψ : R.quotient ⟶ D) : R.Respects (R.projection ≫ ψ) :=
  fun i _ _ _ _ h ↦ congrArg (ψ.app i).toFunctor.map (Quotient.sound _ h)

@[simp↓] theorem projection_comp_naturality_hom_app (ψ : R.quotient ⟶ D) (f : i ⟶ j) (M : F.obj i) :
    ((R.projection ≫ ψ).naturality f).hom.toNatTrans.app M =
      (ψ.naturality f).hom.toNatTrans.app ((Q i).obj M) := by
  rw [StrongTrans.comp_naturality_hom_app, projection_naturality_hom_app]
  erw [Functor.map_id, Category.id_comp]
  rfl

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
  exact e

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
      have e := congrArg (fun t ↦ t.toNatTrans.app M) (m.as.naturality f)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at e
      erw [projection_comp_naturality_hom_app R α, projection_comp_naturality_hom_app R β] at e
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

end CategoryTheory.Pseudofunctor.FiberRel
