/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Map

/-!
# Transporting actions across a monoidal functor

A module over a local algebra isomorphic to `F.obj A` and an identification
of its underlying object with `F.obj W` give an action map in the target.
It agrees with the image of an action on `W` exactly when the identification
lifts to a module isomorphism after restriction of scalars.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace CategoryTheory.Mod

section

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] {A : C} [MonObj A] (W : C)
    (F : C ⥤ D) [F.LaxMonoidal] {B : D} [MonObj B] (a : B ⟶ F.obj A) [IsMonHom a] [IsIso a]
    (X : Mod D B) (e : X.X ≅ F.obj W)

/-- Transport the local action to the images of the given algebra and object. -/
@[instance_reducible] def transportAction : ModObj (F.obj A) (F.obj W) :=
  ModObj.ofIso (asIso a) e

/-- The given isomorphism of underlying objects intertwines the transported action. -/
@[reassoc] theorem transportAction_comm :
    γ[B, X.X] ≫ e.hom = (a ⊗ₘ e.hom) ≫ (transportAction W F a X e).smul := by
  change _ = (a ⊗ₘ e.hom) ≫ (inv a ⊗ₘ e.inv) ≫ γ[B, X.X] ≫ e.hom
  rw [← Category.assoc, tensorHom_comp_tensorHom, IsIso.hom_inv_id,
    Iso.hom_inv_id, tensorHom_id, id_whiskerRight, Category.id_comp]

end

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] {A : C} [MonObj A] (W : C)
    (F : C ⥤ D) [F.Monoidal] {B : D} [MonObj B] (a : B ⟶ F.obj A) [IsMonHom a] [IsIso a]
    (X : Mod D B) (e : X.X ≅ F.obj W)

/-- The local action written as a map between objects in the image of `F`. -/
def transportActionMap : F.obj (A ⊗ W) ⟶ F.obj W :=
  Functor.OplaxMonoidal.δ F A W ≫ (transportAction W F a X e).smul

/-- The transported map is obtained by splitting the tensor product before acting. -/
@[reassoc] theorem transportActionMap_def :
    transportActionMap W F a X e =
      Functor.OplaxMonoidal.δ F A W ≫ (transportAction W F a X e).smul := by
  rfl

/-- The tensor comparison turns the transported map back into the action. -/
@[reassoc (attr := simp)] theorem tensorator_transportActionMap :
    Functor.LaxMonoidal.μ F A W ≫ transportActionMap W F a X e =
      (transportAction W F a X e).smul := by
  rw [transportActionMap, Functor.Monoidal.μ_δ_assoc]

/-- The prescribed local isomorphism lifts to a module isomorphism as soon
as the action map has the specified pullback. -/
def liftIso (m : ModObj A W) (h : F.map m.smul = transportActionMap W F a X e) :
    X ≅ (Mod.comap a).obj ((F.mapMod A).obj { X := W, mod := m }) := by
  refine Mod.mkIso e ?_
  erw [scalarRestriction_smul, Functor.mapMod_obj_smul]
  change γ[B, X.X] ≫ e.hom = B ◁ e.hom ≫ a ▷ F.obj W ≫
    Functor.LaxMonoidal.μ F A W ≫ F.map m.smul
  rw [h, tensorator_transportActionMap, ← tensorHom_def'_assoc]
  exact transportAction_comm W F a X e

@[simp] theorem liftIso_hom_hom (m : ModObj A W) (h : F.map m.smul = transportActionMap W F a X e) :
    (liftIso W F a X e m h).hom.hom = e.hom := by
  unfold liftIso
  erw [Mod.mkIso_hom_hom]

@[simp] theorem liftIso_inv_hom (m : ModObj A W) (h : F.map m.smul = transportActionMap W F a X e) :
    (liftIso W F a X e m h).inv.hom = e.inv := by
  unfold liftIso
  erw [Mod.mkIso_inv_hom]

/-- A local isomorphism lifts precisely when the image action agrees
with the transported action. -/
theorem transportActionMap_iff_lift (m : ModObj A W) :
    F.map m.smul = transportActionMap W F a X e ↔
      ∃ t : X ≅ (Mod.comap a).obj ((F.mapMod A).obj { X := W, mod := m }), t.hom.hom = e.hom := by
  refine ⟨fun h ↦ ⟨liftIso W F a X e m h, liftIso_hom_hom ..⟩, ?_⟩
  rintro ⟨t, ht⟩
  apply (cancel_epi (Functor.LaxMonoidal.μ F A W)).mp
  rw [tensorator_transportActionMap]
  apply (cancel_epi (a ⊗ₘ e.hom)).mp
  rw [← transportAction_comm, tensorHom_def'_assoc, ← ht]
  have h := t.hom.isModHom.smul_hom.symm
  erw [scalarRestriction_smul, Functor.mapMod_obj_smul] at h
  exact h

end CategoryTheory.Mod
