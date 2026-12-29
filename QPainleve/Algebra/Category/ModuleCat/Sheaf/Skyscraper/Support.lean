/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Sheaf.Skyscraper.Adjunction

/-! # Sheaves of modules supported at a closed point -/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TauCeti.SheafOfModules

universe u

namespace SheafOfModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
  {x y : X}

/-- Isomorphisms of sheaves of modules can be detected on linear stalks. -/
theorem isIso_iff_forall_isIso_stalkFunctor_map
    {M N : SheafOfModules.{u} (ringCatSheaf R)} (f : M ⟶ N) :
    IsIso f ↔ ∀ y : X, IsIso ((stalkFunctor R y).map f) := by
  rw [isIso_iff_forall_bijective_stalkMap]
  refine forall_congr' fun y ↦ ?_
  erw [ConcreteCategory.isIso_iff_bijective, ← PresheafOfModules.coe_stalkMapCommRing
    (S := R.obj) y f.val]
  rfl

/-- A skyscraper has zero stalk outside the closure of its defining point. -/
theorem isZero_stalkFunctor_obj_skyscraper_of_not_specializes
    (T : ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat) R.obj x))
    (hxy : ¬ x ⤳ y) :
    IsZero ((stalkFunctor R y).obj ((skyscraperFunctor R x).obj T)) := by
  obtain ⟨U, hU, hy, hx⟩ := not_specializes_iff_exists_open.mp hxy
  let V : Opens X := ⟨U, hU⟩
  let F : TopCat.Presheaf AddCommGrpCat.{u} X := (skyscraper R x T).val.presheaf
  apply ModuleCat.isZero_iff_subsingleton.mpr
  change Subsingleton (F.stalk y)
  apply subsingleton_of_forall_eq (0 : F.stalk y)
  intro t
  obtain ⟨W, hyW, s, rfl⟩ := F.exists_germ_eq t
  let i : W ⊓ V ⟶ W := homOfLE inf_le_left
  have hs : F.map i.op s = 0 := funext fun p ↦ (hx p.down.2).elim
  rw [← F.germ_res_apply i y ⟨hyW, hy⟩ s, hs, map_zero]

/-- At a closed point the unit identifies precisely the sheaves whose other stalks vanish
with skyscrapers of their stalk at the point. -/
theorem isIso_stalkSkyscraperAdjunction_unit_app_iff (hx : IsClosed ({x} : Set X))
    (M : SheafOfModules.{u} (ringCatSheaf R)) :
    IsIso ((stalkSkyscraperAdjunction R x).unit.app M) ↔
      ∀ y : X, y ≠ x → IsZero ((stalkFunctor R y).obj M) := by
  have hz (y : X) (hy : y ≠ x) :=
    isZero_stalkFunctor_obj_skyscraper_of_not_specializes R ((stalkFunctor R x).obj M)
      (y := y) (not_specializes_iff_exists_closed.mpr ⟨{x}, hx, rfl, hy⟩)
  rw [isIso_iff_forall_isIso_stalkFunctor_map]
  constructor
  · intro h y hy
    exact (hz y hy).of_iso (asIso ((stalkFunctor R y).map
      ((stalkSkyscraperAdjunction R x).unit.app M)))
  · intro h y
    by_cases hy : y = x
    · subst y
      exact isIso_of_comp_hom_eq_id _ ((stalkSkyscraperAdjunction R x).left_triangle_components M)
    · exact (h y hy).isIso (hz y hy) _

/-- Skyscrapers at a closed point are exactly the modules supported there. -/
theorem essImage_skyscraperFunctor_iff (hx : IsClosed ({x} : Set X))
    (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (skyscraperFunctor R x).essImage M ↔ ∀ y : X, y ≠ x → IsZero ((stalkFunctor R y).obj M) := by
  rw [← (stalkSkyscraperAdjunction R x).isIso_unit_app_iff_mem_essImage,
    isIso_stalkSkyscraperAdjunction_unit_app_iff R hx]

end SheafOfModules
