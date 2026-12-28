/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# Finite meets of subobjects under functors preserving pullbacks
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [HasPullbacks C] [HasPullbacks D]
    (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F] (X : C)

/-- A functor preserving pullbacks induces a map preserving finite meets of subobjects. -/
noncomputable def subobjectInfTopHom : InfTopHom (Subobject X) (Subobject (F.obj X)) where
  toFun U := Subobject.mk (F.map U.arrow)
  map_top' := Subobject.mk_eq_top_of_isIso _
  map_inf' U V := by
    refine le_antisymm (le_inf ?_ ?_) ?_
    · exact Subobject.mk_le_mk_of_comm (F.map (Subobject.ofLE _ _ inf_le_left))
        (by rw [← F.map_comp, Subobject.ofLE_arrow])
    · exact Subobject.mk_le_mk_of_comm (F.map (Subobject.ofLE _ _ inf_le_right))
        (by rw [← F.map_comp, Subobject.ofLE_arrow])
    · let W := Subobject.mk (F.map U.arrow) ⊓ Subobject.mk (F.map V.arrow)
      let a := Subobject.ofLEMk W (F.map U.arrow) inf_le_left
      let b := Subobject.ofLEMk W (F.map V.arrow) inf_le_right
      have ha : a ≫ F.map U.arrow = W.arrow := Subobject.ofLEMk_comp _
      have hb : b ≫ F.map V.arrow = W.arrow := Subobject.ofLEMk_comp _
      have h := (Subobject.inf_isPullback U V).map F
      refine Subobject.le_mk_of_comm (h.lift a b (ha.trans hb.symm)) ?_
      rw [← Subobject.inf_comp_left U V, F.map_comp, h.lift_fst_assoc]
      exact ha

@[simp] theorem subobjectInfTopHom_apply (U : Subobject X) :
    F.subobjectInfTopHom X U = Subobject.mk (F.map U.arrow) := by rfl

end CategoryTheory.Functor
