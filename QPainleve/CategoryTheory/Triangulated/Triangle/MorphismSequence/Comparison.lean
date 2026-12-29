/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Triangle.Linear
public import QPainleve.CategoryTheory.Triangulated.Triangle.MorphismSequence.Middle
import Mathlib.Algebra.FiveLemma

/-! # Comparing maps of two-block decompositions

The five lemma for the morphism sequence only requires surjectivity on
the preceding diagonal groups and injectivity on the last cross group.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Pretriangulated.Triangle

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ]

section

variable [F.Additive] (T U : Triangle C)

/-- Transport the earlier relation through the two shift comparisons. -/
theorem map_connectingRelation
    (a : T.obj₁⟦(1 : ℤ)⟧ ⟶ U.obj₁) (b : T.obj₃ ⟶ U.obj₃⟦(-1 : ℤ)⟧) :
    connectingRelation (F.mapTriangle.obj T) ℤ (F.mapTriangle.obj U)
      ((F.commShiftIso (1 : ℤ)).inv.app T.obj₁ ≫ F.map a,
        F.map b ≫ (F.commShiftIso (-1 : ℤ)).hom.app U.obj₃) =
      F.map (connectingRelation T ℤ U (a, b)) := by
  have he := (F.mapTriangleInvRotateIso.inv.app U).comm₁
  change F.map U.invRotate.mor₁ ≫ 𝟙 _ =
    (F.commShiftIso (-1 : ℤ)).hom.app U.obj₃ ≫ (F.mapTriangle.obj U).invRotate.mor₁ at he
  rw [Category.comp_id] at he
  simp only [connectingRelation_apply, map_add, map_comp]
  change (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app _) ≫ _ + _ = _
  rw [Category.assoc, Iso.hom_inv_id_app_assoc, Category.assoc, ← he]

/-- Transport the obstruction through the positive shift comparison. -/
theorem map_connectingDifference (a : T.obj₁ ⟶ U.obj₁) (b : T.obj₃ ⟶ U.obj₃) :
    (show F.obj T.obj₃ ⟶ (F.obj U.obj₁)⟦(1 : ℤ)⟧ from
      (F.mapTriangle.obj T).mor₃ ≫ (F.map a)⟦(1 : ℤ)⟧') -
      (show F.obj T.obj₃ ⟶ (F.obj U.obj₁)⟦(1 : ℤ)⟧ from F.map b ≫ (F.mapTriangle.obj U).mor₃) =
      F.map (T.mor₃ ≫ a⟦(1 : ℤ)⟧' - b ≫ U.mor₃) ≫
        (F.commShiftIso (1 : ℤ)).hom.app U.obj₁ := by
  simp only [map_sub, map_comp, Preadditive.sub_comp]
  have he := (F.commShiftIso (1 : ℤ)).hom.naturality a
  simp only [Functor.comp_map] at he
  simp only [mapTriangle, Triangle.mk, Category.assoc, he]

end

variable [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive]
    [HasZeroObject C] [HasZeroObject D] [Pretriangulated C] [Pretriangulated D]
    [F.IsTriangulated] {T U : Triangle C}
    (hT : T ∈ distTriang _) (hU : U ∈ distTriang _)
    (ho : ∀ g : T.obj₁⟦(1 : ℤ)⟧ ⟶ U.obj₃, g = 0)
    (ho' : ∀ g : (F.obj T.obj₁)⟦(1 : ℤ)⟧ ⟶ F.obj U.obj₃, g = 0)
    (h₁ : Function.Surjective (F.map : (T.obj₁⟦(1 : ℤ)⟧ ⟶ U.obj₁) → _))
    (h₃ : Function.Surjective (F.map : (T.obj₃ ⟶ U.obj₃⟦(-1 : ℤ)⟧) → _))
    (hc : Function.Bijective (F.map : (T.obj₃ ⟶ U.obj₁) → _))
    (ha : Function.Bijective (F.map : (T.obj₁ ⟶ U.obj₁) → _))
    (hb : Function.Bijective (F.map : (T.obj₃ ⟶ U.obj₃) → _))
    (hi : Function.Injective (F.map : (T.obj₃ ⟶ U.obj₁⟦(1 : ℤ)⟧) → _))

include hT hU ho ho' h₁ h₃ hc ha hb hi

/-- Comparison on triangle morphisms from just six comparisons between
outer vertices, with one-sided conditions at both extremes. -/
theorem mapTriangle_map_bijective_of_outerComponents :
    Function.Bijective (F.mapTriangle.map : (T ⟶ U) → _) := by
  let V := F.mapTriangle.obj T
  let W := F.mapTriangle.obj U
  have hV := F.map_distinguished T hT
  have hW := F.map_distinguished U hU
  let a := (F.commShiftIso (1 : ℤ)).app T.obj₁
  let b := (F.commShiftIso (-1 : ℤ)).app U.obj₃
  let c := (F.commShiftIso (1 : ℤ)).app U.obj₁
  let i₁ := (CategoryTheory.Linear.leftComp ℤ (F.obj U.obj₁) a.inv) ∘ₗ F.mapLinearMap ℤ
    (X := T.obj₁⟦(1 : ℤ)⟧) (Y := U.obj₁)
  let i₃ := (CategoryTheory.Linear.rightComp ℤ (F.obj T.obj₃) b.hom) ∘ₗ F.mapLinearMap ℤ
    (X := T.obj₃) (Y := U.obj₃⟦(-1 : ℤ)⟧)
  let i₅ := (CategoryTheory.Linear.rightComp ℤ (F.obj T.obj₃) c.hom) ∘ₗ F.mapLinearMap ℤ
    (X := T.obj₃) (Y := U.obj₁⟦(1 : ℤ)⟧)
  refine LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (connectingRelation T ℤ U) (crossMap T ℤ hT hU) (outerComponents T ℤ U)
    (connectingDifference T ℤ U) (connectingRelation V ℤ W) (crossMap V ℤ hV hW)
    (outerComponents V ℤ W) (connectingDifference V ℤ W)
    (i₁.prodMap i₃) (F.mapLinearMap ℤ) (F.mapTriangle.mapLinearMap ℤ)
    ((F.mapLinearMap ℤ).prodMap (F.mapLinearMap ℤ)) i₅ ?_ ?_ ?_ ?_
    (exact_connectingRelation_crossMap T ℤ hT hU ho)
    (exact_crossMap_outerComponents T ℤ hT hU ho)
    (exact_outerComponents_connectingDifference T ℤ hT hU)
    (exact_connectingRelation_crossMap V ℤ hV hW ho')
    (exact_crossMap_outerComponents V ℤ hV hW ho')
    (exact_outerComponents_connectingDifference V ℤ hV hW)
    ?_ hc (ha.prodMap hb) ?_
  · exact LinearMap.ext fun p ↦ map_connectingRelation F T U p.1 p.2
  · apply LinearMap.ext
    intro x
    change crossMap V ℤ hV hW (F.map x) = F.mapTriangle.map (crossMap T ℤ hT hU x)
    ext
    · rw [crossMap_apply_hom₁, mapTriangle_map_hom₁, crossMap_apply_hom₁, F.map_zero]
    · rw [crossMap_apply_hom₂, mapTriangle_map_hom₂, crossMap_apply_hom₂, map_comp, map_comp]
      rfl
    · rw [crossMap_apply_hom₃, mapTriangle_map_hom₃, crossMap_apply_hom₃, F.map_zero]
  · apply LinearMap.ext
    intro x
    change outerComponents V ℤ W (F.mapTriangle.map x) = _
    simp only [outerComponents_apply, LinearMap.comp_apply, LinearMap.prodMap_apply]
    rfl
  · apply LinearMap.ext
    intro p
    simp only [LinearMap.comp_apply, connectingDifference_apply]
    exact F.map_connectingDifference T U p.1 p.2
  · exact ((a.homFromEquiv (Z := F.obj U.obj₁)).surjective.comp h₁).prodMap
      ((b.homToEquiv (Z := F.obj T.obj₃)).surjective.comp h₃)
  · exact (c.homToEquiv (Z := F.obj T.obj₃)).injective.comp hi

/-- With vanishing also in degree zero the comparison is bijective on all
maps of the middle objects. -/
theorem map_bijective_of_triangle_outerComponents
    (hz : ∀ g : T.obj₁ ⟶ U.obj₃, g = 0)
    (hz' : ∀ g : F.obj T.obj₁ ⟶ F.obj U.obj₃, g = 0) :
    Function.Bijective (F.map : (T.obj₂ ⟶ U.obj₂) → _) := by
  have hm := mapTriangle_map_bijective_of_outerComponents F hT hU ho ho' h₁ h₃ hc ha hb hi
  rw [← Function.Bijective.of_comp_iff _ (middleEquiv T ℤ hT hU ho hz).bijective]
  simpa only [Function.comp_def, middleEquiv_apply, mapTriangle_map_hom₂] using
    (middleEquiv (F.mapTriangle.obj T) ℤ (F.map_distinguished _ hT)
      (F.map_distinguished _ hU) ho' hz').bijective.comp hm

end CategoryTheory.Functor
