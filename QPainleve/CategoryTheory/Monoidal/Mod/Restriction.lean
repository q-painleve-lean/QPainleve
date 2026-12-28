/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Transport

/-!
# Restriction of actions to identified objects
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace CategoryTheory.Mod

section

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] {A : C} [MonObj A] {W : C} (F : C ⥤ D)
    [F.LaxMonoidal] {B : D} [MonObj B] (a : B ⟶ F.obj A) [IsMonHom a]
    {X : D} (e : F.obj W ≅ X)

/-- Apply the functor to an action, restrict its scalars along `a` and
transfer it to the specified target object. -/
@[instance_reducible] def restrictAction (m : ModObj A W) : ModObj B X := by
  let V := (Mod.comap a).obj ((F.mapMod A).obj { X := W, mod := m })
  let : IsMonHom (Iso.refl B).hom := inferInstanceAs (IsMonHom (𝟙 B))
  exact ModObj.ofIso (Iso.refl B) (show V.X ≅ X from e)

@[reassoc] theorem restrictAction_smul (m : ModObj A W) :
    (restrictAction F a e m).smul =
      (a ⊗ₘ e.inv) ≫ Functor.LaxMonoidal.μ F A W ≫ F.map m.smul ≫ e.hom := by
  let V := (Mod.comap a).obj ((F.mapMod A).obj { X := W, mod := m })
  change (𝟙 B ⊗ₘ e.inv) ≫ γ[B, V.X] ≫ e.hom = _
  unfold V
  erw [scalarRestriction_smul, Functor.mapMod_obj_smul, Category.assoc, Category.assoc,
    id_tensorHom, tensorHom_def'_assoc]
  rfl

/-- A target action agrees with restriction exactly when the prescribed identification
lifts to a linear isomorphism after scalar restriction. -/
theorem eq_restrictAction_iff_exists_iso (m : ModObj A W) (n : ModObj B X) :
    n = restrictAction F a e m ↔
      ∃ t : ({ X := X, mod := n } : Mod D B) ≅
        (Mod.comap a).obj ((F.mapMod A).obj { X := W, mod := m }), t.hom.hom = e.inv := by
  have h : n = restrictAction F a e m ↔ n.smul ≫ e.inv =
      (a ⊗ₘ e.inv) ≫ Functor.LaxMonoidal.μ F A W ≫ F.map m.smul := by
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, ← restrictAction_smul]
    exact ⟨fun h ↦ congrArg (fun t : ModObj B X ↦ t.smul) h, fun h ↦ ModObj.ext _ _ h⟩
  rw [h]
  constructor
  · intro hn
    refine ⟨Mod.mkIso e.symm ?_, ?_⟩
    · erw [scalarRestriction_smul, Functor.mapMod_obj_smul, ← tensorHom_def'_assoc]
      exact hn
    · erw [Mod.mkIso_hom_hom]
      rfl
  · rintro ⟨t, ht⟩
    have hu := t.hom.isModHom.smul_hom
    erw [scalarRestriction_smul, Functor.mapMod_obj_smul] at hu
    rw [tensorHom_def'_assoc, ← ht]
    exact hu

end

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] {A : C} [MonObj A] {W : C} (F : C ⥤ D)
    [F.Monoidal] {B : D} [MonObj B] (a : B ⟶ F.obj A) [IsMonHom a] [IsIso a]
    {X : D} (e : F.obj W ≅ X)

/-- A local action is the restriction of a given action if and only if the
transported local morphism agrees with the image of the given one. -/
theorem eq_restrictAction_iff (m : ModObj A W) (n : ModObj B X) :
    n = restrictAction F a e m ↔ F.map m.smul =
      transportActionMap W F a { X := X, mod := n } e.symm := by
  have hn := transportAction_comm W F a { X := X, mod := n } e.symm
  have h : n.smul ≫ e.inv =
      (a ⊗ₘ e.inv) ≫ Functor.LaxMonoidal.μ F A W ≫
        transportActionMap W F a { X := X, mod := n } e.symm := by
    rw [tensorator_transportActionMap]
    exact hn
  rw [← cancel_epi (Functor.LaxMonoidal.μ F A W), ← cancel_epi (a ⊗ₘ e.inv), ← h,
    eq_comm (a := (a ⊗ₘ e.inv) ≫ _), Iso.comp_inv_eq, Category.assoc, Category.assoc,
    ← restrictAction_smul]
  exact ⟨fun h ↦ congrArg (fun t : ModObj B X ↦ t.smul) h, fun h ↦ ModObj.ext _ _ h⟩

end CategoryTheory.Mod
