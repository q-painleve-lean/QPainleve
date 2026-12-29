/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Triangle.MorphismSequence.Exact
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal
import TauCeti.CategoryTheory.Triangulated.HomExact
import TauCeti.CategoryTheory.Triangulated.Triangle.Map

/-! # Reading the morphism sequence on the middle terms -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Pretriangulated.Triangle

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    (T : Triangle C) (R : Type*) [Semiring R] [Linear R C]

/-- Pre- and postcompose with the structural arrows to map a cross term
to a map of middle terms. -/
def throughEnds (U : Triangle C) : (T.obj₃ ⟶ U.obj₁) →ₗ[R] (T.obj₂ ⟶ U.obj₂) :=
  (Linear.leftComp R _ T.mor₂) ∘ₗ (Linear.rightComp R _ U.mor₁)

@[simp] theorem throughEnds_apply {U : Triangle C} (f : T.obj₃ ⟶ U.obj₁) :
    throughEnds T R U f = T.mor₂ ≫ f ≫ U.mor₁ := by rfl

variable [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Linear R]

variable [HasZeroObject C] [Pretriangulated C] {U : Triangle C}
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
    middleEquiv T R hT hU ho hz f = f.hom₂ := by rfl

@[simp] theorem middleEquiv_symm_hom₂ (f : T.obj₂ ⟶ U.obj₂) :
    ((middleEquiv T R hT hU ho hz).symm f).hom₂ = f :=
  (middleEquiv T R hT hU ho hz).apply_symm_apply f

/-- End components induced by a given map on the middle terms. -/
def inducedEnds : (T.obj₂ ⟶ U.obj₂) →ₗ[R] (T.obj₁ ⟶ U.obj₁) × (T.obj₃ ⟶ U.obj₃) :=
  outerComponents T R U ∘ₗ (middleEquiv T R hT hU ho hz).symm.toLinearMap

/-- The induced maps are the outer components of the unique triangle lift. -/
theorem inducedEnds_apply (x : T.obj₂ ⟶ U.obj₂) :
    inducedEnds T R hT hU ho hz x =
      (((middleEquiv T R hT hU ho hz).symm x).hom₁,
        ((middleEquiv T R hT hU ho hz).symm x).hom₃) := by
  simp [inducedEnds]

section

variable (hoT : ∀ g : T.obj₁⟦(1 : ℤ)⟧ ⟶ T.obj₃, g = 0)
    (hzT : ∀ g : T.obj₁ ⟶ T.obj₃, g = 0)

@[simp] theorem middleEquiv_symm_id :
    (T.middleEquiv R hT hT hoT hzT).symm (𝟙 T.obj₂) = 𝟙 T := by
  apply (T.middleEquiv R hT hT hoT hzT).injective
  simp

@[simp] theorem inducedEnds_id :
    T.inducedEnds R hT hT hoT hzT (𝟙 T.obj₂) = (𝟙 T.obj₁, 𝟙 T.obj₃) := by
  simp [inducedEnds_apply]

variable {V : Triangle C} (hV : V ∈ distTriang _)
    (hoUV : ∀ g : U.obj₁⟦(1 : ℤ)⟧ ⟶ V.obj₃, g = 0)
    (hzUV : ∀ g : U.obj₁ ⟶ V.obj₃, g = 0)
    (hoTV : ∀ g : T.obj₁⟦(1 : ℤ)⟧ ⟶ V.obj₃, g = 0)
    (hzTV : ∀ g : T.obj₁ ⟶ V.obj₃, g = 0)
    (f : T.obj₂ ⟶ U.obj₂) (g : U.obj₂ ⟶ V.obj₂)

/-- The unique lift of a composite is the composite of the two lifts. -/
theorem middleEquiv_symm_comp :
    (T.middleEquiv R hT hV hoTV hzTV).symm (f ≫ g) =
      (T.middleEquiv R hT hU ho hz).symm f ≫ (U.middleEquiv R hU hV hoUV hzUV).symm g := by
  apply (T.middleEquiv R hT hV hoTV hzTV).injective
  simp

/-- Composition of middle maps induces componentwise composition on both ends. -/
theorem inducedEnds_comp :
    T.inducedEnds R hT hV hoTV hzTV (f ≫ g) =
      ((T.inducedEnds R hT hU ho hz f).1 ≫ (U.inducedEnds R hU hV hoUV hzUV g).1,
       (T.inducedEnds R hT hU ho hz f).2 ≫ (U.inducedEnds R hU hV hoUV hzUV g).2) := by
  simp only [inducedEnds_apply, T.middleEquiv_symm_comp R hT hU ho hz hV hoUV hzUV hoTV hzTV,
    comp_hom₁, comp_hom₃]

end

@[simp] theorem inducedEnds_hom₂ (f : T ⟶ U) :
    inducedEnds T R hT hU ho hz f.hom₂ = (f.hom₁, f.hom₃) := by
  unfold inducedEnds
  rw [← middleEquiv_apply T R hT hU ho hz f]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    outerComponents_apply]

@[reassoc (attr := simp)]
theorem inducedEnds_fst_comp_mor₁ (x : T.obj₂ ⟶ U.obj₂) :
    (inducedEnds T R hT hU ho hz x).1 ≫ U.mor₁ = T.mor₁ ≫ x := by
  simpa only [inducedEnds_apply, middleEquiv_symm_hom₂] using
    ((middleEquiv T R hT hU ho hz).symm x).comm₁.symm

@[reassoc (attr := simp)]
theorem mor₂_comp_inducedEnds_snd (x : T.obj₂ ⟶ U.obj₂) :
    T.mor₂ ≫ (inducedEnds T R hT hU ho hz x).2 = x ≫ U.mor₂ := by
  simpa only [inducedEnds_apply, middleEquiv_symm_hom₂] using
    ((middleEquiv T R hT hU ho hz).symm x).comm₂

/-- The first two commuting squares characterize the induced end maps. -/
theorem inducedEnds_eq_iff (x : T.obj₂ ⟶ U.obj₂) (a : T.obj₁ ⟶ U.obj₁) (b : T.obj₃ ⟶ U.obj₃) :
    inducedEnds T R hT hU ho hz x = (a, b) ↔
      T.mor₁ ≫ x = a ≫ U.mor₁ ∧ T.mor₂ ≫ b = x ≫ U.mor₂ := by
  constructor
  · intro h
    exact ⟨by simpa only [h] using (T.inducedEnds_fst_comp_mor₁ R hT hU ho hz x).symm,
      by simpa only [h] using T.mor₂_comp_inducedEnds_snd R hT hU ho hz x⟩
  · rintro ⟨ha, hb⟩
    exact Prod.ext (U.comp_mor₁_injective hU
      ((forall_shift_hom_eq_zero_iff _ _ (add_neg_cancel (1 : ℤ))).mp ho)
      (by simpa only [inducedEnds_fst_comp_mor₁] using ha))
      (T.mor₂_comp_injective hT ho (by simpa only [mor₂_comp_inducedEnds_snd] using hb.symm))

theorem exact_inducedEnds_connectingDifference :
    Function.Exact (inducedEnds T R hT hU ho hz) (connectingDifference T R U) :=
  (LinearEquiv.precomp_exact_iff_exact (e := (middleEquiv T R hT hU ho hz).symm)).mpr
    (exact_outerComponents_connectingDifference T R hT hU)

theorem exact_throughEnds_inducedEnds :
    Function.Exact (throughEnds T R U) (inducedEnds T R hT hU ho hz) := by
  have he : throughEnds T R U =
      (middleEquiv T R hT hU ho hz).toLinearMap ∘ₗ crossMap T R hT hU := by
    ext
    simp
  rw [he]
  exact ((middleEquiv T R hT hU ho hz).conj_exact_iff_exact (crossMap T R hT hU)
    (outerComponents T R U)).mpr
    (exact_crossMap_outerComponents T R hT hU ho)

include hT hU ho in
theorem exact_connectingRelation_throughEnds :
    Function.Exact (connectingRelation T R U) (throughEnds T R U) := by
  intro f
  rw [← exact_connectingRelation_crossMap T R hT hU ho f]
  exact ⟨fun h ↦ triangle_map_ext hT hU ho (by simpa using h), fun h ↦
    by simpa using congrArg (fun u : T ⟶ U ↦ u.hom₂) h⟩

end CategoryTheory.Pretriangulated.Triangle
