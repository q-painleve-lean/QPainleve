/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Map.Basic

/-!
# Detecting linearity after restricting scalars
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]
    {A : C} [MonObj A] {W Z : Mod C A}
    {B : D} [MonObj B] (a : B ⟶ F.obj A) [IsMonHom a]

/-- If the tensorator and the map on scalar inputs are epi, a local
intertwiner implies the linearity equation after applying the functor. -/
theorem map_smul_hom_of_comap [Epi (LaxMonoidal.μ F A W.X)] [Epi (a ▷ F.obj W.X)]
    (g : (Mod.comap a).obj ((F.mapMod A).obj W) ⟶
      (Mod.comap a).obj ((F.mapMod A).obj Z))
    (b : W.X ⟶ Z.X) (hb : F.map b = g.hom) :
    F.map (γ[A, W.X] ≫ b) = F.map (A ◁ b ≫ γ[A, Z.X]) := by
  have h : (a ▷ F.obj W.X ≫ LaxMonoidal.μ F A W.X ≫
      F.map γ[A, W.X]) ≫ F.map b =
    B ◁ F.map b ≫ a ▷ F.obj Z.X ≫ LaxMonoidal.μ F A Z.X ≫
      F.map γ[A, Z.X] := by
    have h := g.isModHom.smul_hom
    erw [Mod.scalarRestriction_smul, Functor.mapMod_obj_smul, Mod.scalarRestriction_smul,
      Functor.mapMod_obj_smul] at h
    rw [hb]
    exact h
  rw [Category.assoc, Category.assoc, whisker_exchange_assoc,
    μ_natural_right_assoc, ← Functor.map_comp, ← Functor.map_comp] at h
  exact (cancel_epi (LaxMonoidal.μ F A W.X)).mp
    ((cancel_epi (a ▷ F.obj W.X)).mp h)

end CategoryTheory.Functor
