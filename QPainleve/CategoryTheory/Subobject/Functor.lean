/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.Basic

/-! # Mapping subobjects with monic images -/

public noncomputable section

open CategoryTheory.Subobject

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X : C} {U V : Subobject X} (h : U ≤ V)

include h in
/-- Order is preserved as soon as both inclusions stay monic. -/
theorem subobjectMk_map_arrow_le [Mono (F.map U.arrow)] [Mono (F.map V.arrow)] :
    Subobject.mk (F.map U.arrow) ≤ Subobject.mk (F.map V.arrow) :=
  mk_le_mk_of_comm (F.map (ofLE U V h)) (by rw [← F.map_comp, ofLE_arrow])

/-- Mapping the canonical representative of a mono gives the same subobject as
mapping the original mono. -/
@[simp] theorem subobjectMk_map_arrow_mk {A : C} (m : A ⟶ X) [Mono m]
    [Mono (F.map m)] [Mono (F.map (Subobject.mk m).arrow)] :
    Subobject.mk (F.map (Subobject.mk m).arrow) = Subobject.mk (F.map m) := by
  apply Subobject.mk_eq_mk_of_comm _ _ (F.mapIso (Subobject.underlyingIso m))
  rw [Functor.mapIso_hom, ← F.map_comp, Subobject.underlyingIso_hom_comp_eq_mk]

end CategoryTheory.Functor
