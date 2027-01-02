/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Image
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Subobject.Limits
import TauCeti.CategoryTheory.Subobject.Limits

/-! # Suprema of images of colimit cofans and functors preserving coproducts -/

public noncomputable section

open CategoryTheory.Limits

universe w w'

namespace CategoryTheory.Subobject

/-- The images of the injections of any colimit cofan have `⊤` as least upper bound. -/
theorem isLUB_imageSubobject_cofan_top {C : Type*} [Category* C]
    {I : Type*} {X : I → C} {c : Cofan X} (hc : IsColimit c) [∀ i, HasImage (c.inj i)] :
    IsLUB (Set.range fun i ↦ imageSubobject (c.inj i)) ⊤ := by
  have (i : I) : HasImage (c.inj i ≫ 𝟙 c.pt) := by
    rw [Category.comp_id]; infer_instance
  have h := isLUB_imageSubobject_cofan hc (𝟙 c.pt)
  simp only [Category.comp_id] at h
  rwa [imageSubobject_mono, ← top_eq_id] at h

/-- The images of the coproduct injections have `⊤` as least upper bound. -/
theorem isLUB_imageSubobject_sigmaι_top {C : Type*} [Category* C]
    {I : Type*} (X : I → C) [HasCoproduct X] [∀ i, HasImage (Sigma.ι X i)] :
    IsLUB (Set.range fun i ↦ imageSubobject (Sigma.ι X i)) ⊤ := by
  have (i : I) : HasImage ((Cofan.mk (∐ X) (Sigma.ι X)).inj i) := by
    rw [cofan_mk_inj]; infer_instance
  exact isLUB_imageSubobject_cofan_top (coproductIsCoproduct X)

/-- The images of the coproduct injections join to the top subobject. -/
@[simp] theorem iSup_imageSubobject_sigmaι_eq_top {C : Type*} [Category* C]
    [LocallySmall.{w} C] [WellPowered.{w} C] [HasCoproducts.{w} C] [HasImages C]
    {I : Type*} (X : I → C) [HasCoproduct X] :
    ⨆ i, imageSubobject (Sigma.ι X i) = ⊤ :=
  (isLUB_imageSubobject_sigmaι_top X).iSup_eq

end CategoryTheory.Subobject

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
