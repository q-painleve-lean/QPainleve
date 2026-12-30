/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Map.Functoriality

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

open MonoidalLeftAction

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalLeftAction C D] {B B' : C}
    [MonObj B] [MonObj B']

/-- An isomorphism of underlying objects lifts to a module isomorphism exactly
when its forward morphism is linear. -/
theorem isModHom_iff_exists_iso {X Y : Mod D B} (e : X.X ≅ Y.X) :
    IsModHom B e.hom ↔ ∃ t : X ≅ Y, t.hom.hom = e.hom := by
  refine ⟨fun h ↦ ⟨Mod.mkIso' e, Mod.mkIso'_hom_hom e⟩, ?_⟩
  rintro ⟨t, ht⟩
  rw [← ht]
  exact t.hom.isModHom

/-- Transport by a pair of isomorphisms intertwines the actions. -/
@[reassoc] theorem ofIso_smul_comm {X Y : D} [ModObj B X] (a : B ≅ B') [IsMonHom a.hom]
    (e : X ≅ Y) :
    γ[B, X] ≫ e.hom = (a.hom ⊙ₗₘ e.hom) ≫ (ModObj.ofIso a e).smul := by
  change _ = (a.hom ⊙ₗₘ e.hom) ≫ (a.inv ⊙ₗₘ e.inv) ≫ γ[B, X] ≫ e.hom
  rw [← Category.assoc, ← actionHom_comp, Iso.hom_inv_id,
    Iso.hom_inv_id, id_actionHom, actionHomRight_id, Category.id_comp]

end

/-- Linearity into an image with restricted scalars, expressed using the lax tensorator. -/
theorem isModHom_comap_mapMod_iff {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] {A : C} [MonObj A] {W : C}
    (F : C ⥤ D) [F.LaxMonoidal] {B : D} [MonObj B] (a : B ⟶ F.obj A) [IsMonHom a]
    (X : Mod D B) (m : ModObj A W) (x : X.X ⟶ F.obj W) :
    IsModHom B (show X.X ⟶ ((Mod.comap a).obj ((F.mapMod A).obj
      { X := W, mod := m })).X from x) ↔
      γ[B, X.X] ≫ x = (a ⊗ₘ x) ≫ Functor.LaxMonoidal.μ F A W ≫ F.map m.smul := by
  constructor
  · intro h
    have hu := h.smul_hom
    erw [scalarRestriction_smul, Functor.mapMod_obj_smul] at hu
    rw [tensorHom_def'_assoc]
    exact hu
  · intro h
    constructor
    erw [scalarRestriction_smul, Functor.mapMod_obj_smul, ← tensorHom_def'_assoc]
    exact h

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] {A : C} [MonObj A] (W : C)
    (F : C ⥤ D) [F.Monoidal] {B : D} [MonObj B] (a : B ⟶ F.obj A) [IsMonHom a] [IsIso a]
    (X : Mod D B) (e : X.X ≅ F.obj W)

/-- The local action written as a map between objects in the image of `F`. -/
def transportActionMap : F.obj (A ⊗ W) ⟶ F.obj W :=
  Functor.OplaxMonoidal.δ F A W ≫ (ModObj.ofIso (asIso a) e).smul

/-- The transported map is obtained by splitting the tensor product before acting. -/
@[reassoc] theorem transportActionMap_def :
    transportActionMap W F a X e =
      Functor.OplaxMonoidal.δ F A W ≫ (ModObj.ofIso (asIso a) e).smul := by
  rfl

/-- The tensor comparison turns the transported map back into the action. -/
@[reassoc (attr := simp)] theorem tensorator_transportActionMap :
    Functor.LaxMonoidal.μ F A W ≫ transportActionMap W F a X e =
      (ModObj.ofIso (asIso a) e).smul := by
  rw [transportActionMap, Functor.Monoidal.μ_δ_assoc]

private theorem isModHom_of_transportActionMap (m : ModObj A W)
    (h : F.map m.smul = transportActionMap W F a X e) :
    IsModHom B (show X.X ⟶ ((Mod.comap a).obj ((F.mapMod A).obj
      { X := W, mod := m })).X from e.hom) := by
  apply (isModHom_comap_mapMod_iff F a X m e.hom).mpr
  rw [h, tensorator_transportActionMap]
  exact ofIso_smul_comm (asIso a) e

/-- The prescribed local isomorphism lifts to a module isomorphism as soon
as the action map has the specified pullback. -/
def isoOfTransportActionMap (m : ModObj A W) (h : F.map m.smul = transportActionMap W F a X e) :
    X ≅ (Mod.comap a).obj ((F.mapMod A).obj { X := W, mod := m }) := by
  let := isModHom_of_transportActionMap W F a X e m h
  exact Mod.mkIso' e

@[simp] theorem isoOfTransportActionMap_hom_hom (m : ModObj A W)
    (h : F.map m.smul = transportActionMap W F a X e) :
    (isoOfTransportActionMap W F a X e m h).hom.hom = e.hom := by
  unfold isoOfTransportActionMap
  erw [Mod.mkIso'_hom_hom]

@[simp] theorem isoOfTransportActionMap_inv_hom (m : ModObj A W)
    (h : F.map m.smul = transportActionMap W F a X e) :
    (isoOfTransportActionMap W F a X e m h).inv.hom = e.inv := by
  unfold isoOfTransportActionMap
  erw [Mod.mkIso'_inv_hom]

/-- A local isomorphism lifts precisely when the image action agrees
with the transported action. -/
theorem transportActionMap_iff_lift (m : ModObj A W) :
    F.map m.smul = transportActionMap W F a X e ↔
      ∃ t : X ≅ (Mod.comap a).obj ((F.mapMod A).obj { X := W, mod := m }), t.hom.hom = e.hom := by
  erw [← isModHom_iff_exists_iso (X := X)
    (Y := (Mod.comap a).obj ((F.mapMod A).obj { X := W, mod := m })) e]
  refine ⟨isModHom_of_transportActionMap W F a X e m, fun h ↦ ?_⟩
  apply (cancel_epi (Functor.LaxMonoidal.μ F A W)).mp
  rw [tensorator_transportActionMap]
  apply (cancel_epi (a ⊗ₘ e.hom)).mp
  erw [← ofIso_smul_comm (asIso a) e]
  exact ((isModHom_comap_mapMod_iff F a X m e.hom).mp h).symm

end CategoryTheory.Mod
