/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.Data.Fintype.Lattice

/-!
# Finite meets of subobjects under functors preserving pullbacks
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w'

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

variable [LocallySmall.{w} C] [WellPowered.{w} C] [HasWidePullbacks.{w} C]
    [HasImages C] [HasCoproducts.{w} C] [InitialMonoClass C]
    [LocallySmall.{w'} D] [WellPowered.{w'} D] [HasWidePullbacks.{w'} D]
    [HasImages D] [HasCoproducts.{w'} D] [InitialMonoClass D]
    {I : Type*} [Finite I] {M : C} (U : I → Subobject M)

/-- A pullback-preserving functor preserves finite intersections of subobjects. -/
theorem mk_map_iInf_arrow :
    Subobject.mk (F.map (⨅ i, U i).arrow) = ⨅ i, Subobject.mk (F.map (U i).arrow) := by
  let := Fintype.ofFinite I
  have h := map_finset_inf (F.subobjectInfTopHom M) Finset.univ U
  rw [Finset.inf_univ_eq_iInf, Finset.inf_univ_eq_iInf] at h
  simpa only [subobjectInfTopHom_apply, Function.comp_def] using h

/-- Identify the image of the intersection object with the intersection of its images. -/
def mapInfIso : F.obj (⨅ i, U i : Subobject M) ≅
    (⨅ i, Subobject.mk (F.map (U i).arrow) : Subobject (F.obj M)) :=
  Subobject.isoOfMkEq _ _ (F.mk_map_iInf_arrow U)

/-- The comparison respects the inclusions into the ambient object. -/
@[reassoc (attr := simp)]
theorem mapInfIso_hom_arrow :
    (F.mapInfIso U).hom ≫ (⨅ i, Subobject.mk (F.map (U i).arrow)).arrow =
      F.map (⨅ i, U i).arrow := by
  unfold mapInfIso
  apply Subobject.ofMkLE_arrow

/-- The inverse comparison respects the inclusions into the ambient object. -/
@[reassoc (attr := simp)]
theorem mapInfIso_inv_arrow :
    (F.mapInfIso U).inv ≫ F.map (⨅ i, U i).arrow =
      (⨅ i, Subobject.mk (F.map (U i).arrow)).arrow :=
  ((F.mapInfIso U).eq_inv_comp.mpr (F.mapInfIso_hom_arrow U)).symm

end CategoryTheory.Functor
