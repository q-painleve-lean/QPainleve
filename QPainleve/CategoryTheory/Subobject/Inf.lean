/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.Data.Set.Finite.Lattice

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
    have h := (Subobject.inf_isPullback U V).map F
    change Subobject.mk (F.map (U ⊓ V).arrow) =
      (Subobject.map (F.map U.arrow)).obj
        ((Subobject.pullback (F.map U.arrow)).obj (Subobject.mk (F.map V.arrow)))
    rw [Subobject.pullback_obj_mk h.flip, Subobject.map_mk]
    exact Subobject.mk_eq_mk_of_comm _ _ (Iso.refl _) (by
      rw [Iso.refl_hom, Category.id_comp, ← F.map_comp, Subobject.ofLE_arrow])

@[simp] theorem subobjectInfTopHom_apply (U : Subobject X) :
    F.subobjectInfTopHom X U = Subobject.mk (F.map U.arrow) := by rfl

/-- On a concrete inclusion the meet homomorphism maps the original monomorphism. -/
@[simp high] theorem subobjectInfTopHom_mk {A : C} (m : A ⟶ X) [Mono m] :
    F.subobjectInfTopHom X (Subobject.mk m) = Subobject.mk (F.map m) := by
  apply Subobject.mk_eq_mk_of_comm _ _ (F.mapIso (Subobject.underlyingIso m))
  rw [Functor.mapIso_hom, ← F.map_comp, Subobject.underlyingIso_hom_comp_eq_mk]

variable [LocallySmall.{w} C] [WellPowered.{w} C] [HasWidePullbacks.{w} C]
    [HasImages C] [HasCoproducts.{w} C] [InitialMonoClass C]
    [LocallySmall.{w'} D] [WellPowered.{w'} D] [HasWidePullbacks.{w'} D]
    [HasImages D] [HasCoproducts.{w'} D] [InitialMonoClass D]
    {I : Type*} [Finite I] {M : C} (U : I → Subobject M)

/-- A pullback-preserving functor preserves finite intersections of subobjects. -/
@[simp] theorem mk_map_iInf_arrow :
    Subobject.mk (F.map (⨅ i, U i).arrow) = ⨅ i, Subobject.mk (F.map (U i).arrow) := by
  exact Set.map_finite_iInf (F.subobjectInfTopHom M) U

/-- Compute the image of a mapped finite intersection as the intersection of the images. -/
@[simp] theorem imageSubobject_map_iInf_arrow :
    imageSubobject (F.map (⨅ i, U i).arrow) = ⨅ i, imageSubobject (F.map (U i).arrow) := by
  simpa only [imageSubobject_mono] using F.mk_map_iInf_arrow U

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
