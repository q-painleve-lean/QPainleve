/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.MapIso
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-! # Submodule images of labels under a functor to modules -/

public section

open CategoryTheory LinearMap

universe v

namespace CategoryTheory.Functor

variable {C R : Type*} [Category* C] [Ring R] (G : C ⥤ ModuleCat.{v} R)
    {X Y : C}

/-- The images of subobjects in the module of sections are monotone even
when the functor does not preserve monomorphisms. -/
theorem monotone_range_map_arrow (X : C) :
    Monotone fun P : Subobject X ↦ LinearMap.range (G.map P.arrow).hom := by
  intro P Q h
  dsimp only
  rw [← Subobject.ofLE_arrow h, G.map_comp, ModuleCat.hom_comp]
  exact range_comp_le_range _ _

/-- The range of the mapped inclusion of a subobject is carried onto
the corresponding range by the ambient isomorphism. The functor need
not preserve monomorphisms. -/
theorem range_map_mapIsoToOrderIso (e : X ≅ Y) (P : Subobject X) :
    LinearMap.range (G.map (Subobject.mapIsoToOrderIso e P).arrow).hom =
      (LinearMap.range (G.map P.arrow).hom).map (G.map e.hom).hom := by
  let d := Subobject.mapIsoToOrderIsoObjIso e P
  have hd : LinearMap.range (G.map d.hom).hom = ⊤ :=
    range_eq_top.mpr (G.mapIso d).toLinearEquiv.surjective
  rw [← range_comp_of_range_eq_top _ hd, ← range_comp]
  change LinearMap.range (G.map d.hom ≫ G.map _).hom = LinearMap.range (G.map _ ≫ G.map _).hom
  rw [← G.map_comp, ← G.map_comp, Subobject.mapIsoToOrderIsoObjIso_hom_arrow]

end CategoryTheory.Functor
