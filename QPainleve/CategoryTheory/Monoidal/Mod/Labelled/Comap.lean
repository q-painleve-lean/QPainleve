/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Comap

/-!
# Restriction of scalars on labelled modules
-/

public noncomputable section

open CategoryTheory

namespace CategoryTheory.Mod.Labelled

variable {C : Type*} [Category* C] [MonoidalCategory C]
    {A B : C} [MonObj A] [MonObj B] {I G : Type*}

/-- Restriction of scalars does not change the underlying object or any of its subobjects. -/
@[expose, simps! obj_W obj_step map_iso]
def restrict (f : B ⟶ A) [IsMonHom f] : Labelled I G A ⥤ Labelled I G B where
  obj X := ⟨(Mod.comap f).obj X.W, X.step⟩
  map g := ⟨(Mod.comap f).mapIso g.iso, g.map_step⟩
  map_id _ := Arrow.ext (Iso.ext (Mod.hom_ext _ _ rfl))
  map_comp _ _ := Arrow.ext (Iso.ext (Mod.hom_ext _ _ rfl))

variable (a : B ≅ A) [IsMonHom a.hom]

local notation "E" => Mod.comapEquivalence (D := C) a

/-- An isomorphism of algebras gives an equivalence even with all steps retained. -/
@[expose] def restrictEquivalence : Labelled I G A ≌ Labelled I G B where
  functor := restrict a.hom
  inverse := restrict a.inv
  unitIso := NatIso.ofComponents (fun X ↦ (Groupoid.isoEquivHom _ _).symm
    ⟨(E).unitIso.app X.W, fun i n ↦ by
      have h : (Mod.forget A).mapIso ((E).unitIso.app X.W) = Iso.refl X.W.X :=
        Iso.ext (Mod.comapEquivalence_unitIso_hom_app_hom a X.W)
      exact (congrArg (fun e : X.W.X ≅ X.W.X ↦ Subobject.mapIsoToOrderIso e (X.step i n)) h).trans
        (Subobject.map_id _)⟩)
    (fun f ↦ Arrow.ext (Iso.ext ((E).unitIso.hom.naturality f.iso.hom)))
  counitIso := NatIso.ofComponents (fun X ↦ (Groupoid.isoEquivHom _ _).symm
    ⟨(E).counitIso.app X.W, fun i n ↦ by
      have h : (Mod.forget B).mapIso ((E).counitIso.app X.W) = Iso.refl X.W.X :=
        Iso.ext (Mod.comapEquivalence_counitIso_hom_app_hom a X.W)
      exact (congrArg (fun e : X.W.X ≅ X.W.X ↦ Subobject.mapIsoToOrderIso e (X.step i n)) h).trans
        (Subobject.map_id _)⟩)
    (fun f ↦ Arrow.ext (Iso.ext ((E).counitIso.hom.naturality f.iso.hom)))
  functor_unitIso_comp X := Arrow.ext (Iso.ext ((E).functor_unitIso_comp X.W))

@[simp] theorem restrictEquivalence_functor :
    (restrictEquivalence (I := I) (G := G) a).functor = restrict a.hom := by rfl

@[simp] theorem restrictEquivalence_inverse :
    (restrictEquivalence (I := I) (G := G) a).inverse = restrict a.inv := by rfl

@[simp] theorem restrictEquivalence_unitIso_hom_app_hom (X : Labelled I G A) :
    ((restrictEquivalence a).unitIso.hom.app X).iso.hom.hom = 𝟙 X.W.X :=
  Mod.comapEquivalence_unitIso_hom_app_hom a X.W

@[simp] theorem restrictEquivalence_unitIso_inv_app_hom (X : Labelled I G A) :
    ((restrictEquivalence a).unitIso.inv.app X).iso.hom.hom = 𝟙 X.W.X :=
  Mod.comapEquivalence_unitIso_inv_app_hom a X.W

@[simp] theorem restrictEquivalence_counitIso_hom_app_hom (X : Labelled I G B) :
    ((restrictEquivalence a).counitIso.hom.app X).iso.hom.hom = 𝟙 X.W.X :=
  Mod.comapEquivalence_counitIso_hom_app_hom a X.W

@[simp] theorem restrictEquivalence_counitIso_inv_app_hom (X : Labelled I G B) :
    ((restrictEquivalence a).counitIso.inv.app X).iso.hom.hom = 𝟙 X.W.X :=
  Mod.comapEquivalence_counitIso_inv_app_hom a X.W

end CategoryTheory.Mod.Labelled
