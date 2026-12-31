/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

/-! # Fullness and equality of images in the Grothendieck construction -/

public section

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

open CategoryTheory.Functor Opposite Bicategory StrongTrans

universe u v u₁ v₁

variable {S : Type u} [Category.{v} S] {F G : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{v₁, u₁}}
    (η : F ⟶ G)

instance [∀ i, (η.app i).toFunctor.Full] : (map η).Full where
  map_surjective {X Y} φ := by
    refine ⟨⟨φ.base, (η.app ⟨op X.base⟩).toFunctor.preimage
      (φ.fiber ≫ (η.naturality φ.base.op.toLoc).inv.toNatTrans.app Y.fiber)⟩,
      Hom.ext _ _ rfl ?_⟩
    erw [map_map_fiber, Functor.map_preimage, Category.assoc,
      Cat.Hom.inv_hom_id_toNatTrans_app, eqToHom_refl]
    rfl

/-- Comparison is possible only over the same base arrow. Once the bases
are identified, the naturality constraint cancels. -/
theorem map_map_eq_iff {X Y : ∫ᶜ F} (φ ψ : X ⟶ Y) :
    (map η).map φ = (map η).map ψ ↔
      ∃ h : φ.base = ψ.base, (η.app ⟨op X.base⟩).toFunctor.map φ.fiber =
        (η.app ⟨op X.base⟩).toFunctor.map
          (ψ.fiber ≫ eqToHom (by rw [h])) := by
  obtain ⟨a, x⟩ := φ
  obtain ⟨b, y⟩ := ψ
  rw [Hom.ext_iff]
  change (∃ h : a = b, _) ↔ ∃ h : a = b, _
  refine exists_congr fun h ↦ ?_
  subst b
  erw [map_map_fiber, map_map_fiber, eqToHom_refl, Category.comp_id, eqToHom_refl,
    Category.comp_id, cancel_mono]

/-- On vertical arrows equality can be checked in the original fibre, without
using any universe enlargement of its category. -/
theorem map_ι_map_eq_iff (A : S) {X Y : F.obj ⟨op A⟩} (f g : X ⟶ Y) :
    (map η).map ((ι F A).map f) = (map η).map ((ι F A).map g) ↔
      (η.app ⟨op A⟩).toFunctor.map f = (η.app ⟨op A⟩).toFunctor.map g := by
  rw [map_map_eq_iff]
  -- Both base arrows are identities, so the transport is along reflexivity.
  refine (show (∃ h : _, _) ↔ _ from
    ⟨fun ⟨_, e⟩ ↦ e, fun e ↦ ⟨rfl, e⟩⟩).trans ?_
  erw [eqToHom_refl, Category.comp_id, ι_map_fiber, ι_map_fiber]
  let L := (η.app ⟨op A⟩).toFunctor
  let e := (F.mapId ⟨op A⟩).inv.toNatTrans.app Y
  change L.map (f ≫ e) = L.map (g ≫ e) ↔ _
  rw [Functor.map_comp, Functor.map_comp, cancel_mono]

end CategoryTheory.Pseudofunctor.CoGrothendieck
