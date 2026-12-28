/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Image
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import TauCeti.CategoryTheory.Subobject.Limits

/-! # Suprema of images under functors preserving coproducts -/

public noncomputable section

open CategoryTheory.Limits

universe w w'

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]
    [LocallySmall.{w} C] [WellPowered.{w} C] [HasWidePullbacks.{w} C] [HasImages C]
    [HasCoproducts.{w} C] [InitialMonoClass C]
    [LocallySmall.{w'} D] [WellPowered.{w'} D] [HasWidePullbacks.{w'} D] [HasImages D]
    [HasCoproducts.{w'} D] [InitialMonoClass D] [Balanced D] [HasEqualizers D]
    (F : C ⥤ D) {I : Type*} {M : C} (U : I → Subobject M)
    [HasCoproduct fun i ↦ (U i : C)]
    [PreservesColimit (Discrete.functor fun i ↦ (U i : C)) F]

/-- Images of subobjects commute with a join if the corresponding coproduct
and the epimorphism onto the join are preserved. -/
@[simp] theorem imageSubobject_map_iSup_arrow
    [Epi (F.map (factorThruImageSubobject (Sigma.desc fun i ↦ (U i).arrow)))] :
    imageSubobject (F.map (⨆ i, U i).arrow) = ⨆ i, imageSubobject (F.map (U i).arrow) := by
  rw [isLUB_iSup.unique (Subobject.isLUB_imageSubobject_sigmaDesc U),
    F.imageSubobject_map_imageSubobject_arrow]
  have hc := isColimitOfHasCoproductOfPreservesColimit F (fun i ↦ (U i : C))
  have hl := Subobject.isLUB_imageSubobject_cofan hc (F.map (Sigma.desc fun i ↦ (U i).arrow))
  have he (i : I) : F.map (Sigma.ι (fun j ↦ (U j : C)) i) ≫
      F.map (Sigma.desc fun j ↦ (U j).arrow) = F.map (U i).arrow := by
    rw [← F.map_comp, Sigma.ι_comp_desc]
  change IsLUB (Set.range fun i ↦ imageSubobject
    (F.map (Sigma.ι (fun j ↦ (U j : C)) i) ≫ F.map (Sigma.desc fun j ↦ (U j).arrow))) _ at hl
  simp only [he] at hl
  exact hl.unique isLUB_iSup

end CategoryTheory.Functor
