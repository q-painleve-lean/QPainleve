/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Triangle.MorphismSequence.Exact
import TauCeti.CategoryTheory.Triangulated.Triangle.Map

/-! # Reading the morphism sequence on the middle terms -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Pretriangulated.Triangle

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    (R : Type*) [Semiring R] [Linear R C]

/-- Pre- and postcompose with the structural arrows to map a cross term
to a map of middle terms. -/
def throughEnds (T U : Triangle C) : (T.obj₃ ⟶ U.obj₁) →ₗ[R] (T.obj₂ ⟶ U.obj₂) :=
  (Linear.leftComp R _ T.mor₂) ∘ₗ (Linear.rightComp R _ U.mor₁)

@[simp] theorem throughEnds_apply {T U : Triangle C} (f : T.obj₃ ⟶ U.obj₁) :
    throughEnds R T U f = T.mor₂ ≫ f ≫ U.mor₁ := by rfl

variable [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Linear R]

variable [HasZeroObject C] [Pretriangulated C] {T U : Triangle C}
    (hT : T ∈ distTriang _) (hU : U ∈ distTriang _)
    (ho : ∀ g : T.obj₁⟦(1 : ℤ)⟧ ⟶ U.obj₃, g = 0)

variable (hz : ∀ g : T.obj₁ ⟶ U.obj₃, g = 0)

/-- Under the two reverse vanishings, every map of middle terms extends uniquely. -/
def middleEquiv : (T ⟶ U) ≃ₗ[R] (T.obj₂ ⟶ U.obj₂) :=
  LinearEquiv.ofBijective
    { toFun := fun f ↦ f.hom₂
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ((Function.bijective_iff_existsUnique _).mpr fun f ↦
      existsUnique_triangle_map hT hU ho f (hz _))

@[simp] theorem middleEquiv_apply (f : T ⟶ U) :
    middleEquiv R hT hU ho hz f = f.hom₂ := by rfl

@[simp] theorem middleEquiv_symm_hom₂ (f : T.obj₂ ⟶ U.obj₂) :
    ((middleEquiv R hT hU ho hz).symm f).hom₂ = f :=
  (middleEquiv R hT hU ho hz).apply_symm_apply f

/-- End components induced by a given map on the middle terms. -/
def inducedEnds : (T.obj₂ ⟶ U.obj₂) →ₗ[R] (T.obj₁ ⟶ U.obj₁) × (T.obj₃ ⟶ U.obj₃) :=
  outerComponents R T U ∘ₗ (middleEquiv R hT hU ho hz).symm.toLinearMap

@[simp] theorem inducedEnds_hom₂ (f : T ⟶ U) :
    inducedEnds R hT hU ho hz f.hom₂ = (f.hom₁, f.hom₃) := by
  unfold inducedEnds
  rw [← middleEquiv_apply R hT hU ho hz f]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    outerComponents_apply]

theorem exact_inducedEnds_connectingDifference :
    Function.Exact (inducedEnds R hT hU ho hz) (connectingDifference R T U) :=
  (LinearEquiv.precomp_exact_iff_exact (e := (middleEquiv R hT hU ho hz).symm)).mpr
    (exact_outerComponents_connectingDifference R hT hU)

theorem exact_throughEnds_inducedEnds :
    Function.Exact (throughEnds R T U) (inducedEnds R hT hU ho hz) := by
  have he : throughEnds R T U =
      (middleEquiv R hT hU ho hz).toLinearMap ∘ₗ crossMap R hT hU := by
    ext
    simp
  rw [he]
  exact ((middleEquiv R hT hU ho hz).conj_exact_iff_exact (crossMap R hT hU)
    (outerComponents R T U)).mpr
    (exact_crossMap_outerComponents R hT hU ho)

include hT hU ho in
theorem exact_connectingRelation_throughEnds :
    Function.Exact (connectingRelation R T U) (throughEnds R T U) := by
  intro f
  rw [← exact_connectingRelation_crossMap R hT hU ho f]
  exact ⟨fun h ↦ triangle_map_ext hT hU ho (by simpa using h), fun h ↦
    by simpa using congrArg (fun u : T ⟶ U ↦ u.hom₂) h⟩

end CategoryTheory.Pretriangulated.Triangle
