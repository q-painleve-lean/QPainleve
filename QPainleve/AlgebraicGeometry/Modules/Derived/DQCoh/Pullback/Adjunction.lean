/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.DQCoh.Pullback.Basic
public import QPainleve.CategoryTheory.Adjunction.Shift
public import TauCeti.CategoryTheory.ObjectProperty.Orthogonal
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Coproduct
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-! # The pullback adjunction on quasi-coherent complexes -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] (f : X ⟶ Y)

variable [QuasiCompact f] [QuasiSeparated f]

/-- Derived direct image on quasi-coherent complexes for a quasi-compact
quasi-separated morphism. -/
abbrev totalDirectImageDQCoh : (DQCoh X).FullSubcategory ⥤ (DQCoh Y).FullSubcategory :=
  (DQCoh Y).lift ((DQCoh X).ι ⋙ f.totalDirectImage) fun K ↦ f.totalDirectImage_mem_DQCoh K.property

/-- Membership in the restricted kernel can be checked in the ambient derived category. -/
@[simp]
lemma isZero_totalDirectImageDQCoh_obj_iff (K : (DQCoh X).FullSubcategory) :
    IsZero (f.totalDirectImageDQCoh.obj K) ↔ IsZero (f.totalDirectImage.obj K.obj) :=
  ((DQCoh Y).ι.isZero_obj_iff (f.totalDirectImageDQCoh.obj K)).symm

/-- The unbounded derived pullback and direct image adjunction on quasi-coherent complexes. -/
def derivedPullbackDQCohAdj : f.derivedPullbackDQCoh ⊣ f.totalDirectImageDQCoh :=
  f.derivedPullbackAdj.fullSubcategory (P := DQCoh Y) (Q := DQCoh X)
    (fun K ↦ f.derivedPullback_mem_DQCoh K.property)
    (fun K ↦ f.totalDirectImage_mem_DQCoh K.property)

instance : f.derivedPullbackDQCohAdj.CommShift ℤ := by
  unfold derivedPullbackDQCohAdj
  infer_instance

instance : f.derivedPullbackDQCohAdj.IsTriangulated :=
  Adjunction.IsTriangulated.mk' _

instance : f.derivedPullbackDQCoh.IsLeftAdjoint := f.derivedPullbackDQCohAdj.isLeftAdjoint

instance : f.totalDirectImageDQCoh.IsRightAdjoint := f.derivedPullbackDQCohAdj.isRightAdjoint

instance (J : Type*) [_root_.Small.{u} J] :
    PreservesColimitsOfShape (Discrete J) f.totalDirectImageDQCoh := by
  unfold totalDirectImageDQCoh
  infer_instance

/-- Forgetting quasi-coherence recovers the original unit. -/
@[simp]
lemma derivedPullbackDQCohAdj_unit_app_hom (K : (DQCoh Y).FullSubcategory) :
    (f.derivedPullbackDQCohAdj.unit.app K).hom = f.derivedPullbackAdj.unit.app K.obj := by
  simp [derivedPullbackDQCohAdj]

/-- Forgetting quasi-coherence recovers the original counit. -/
@[simp]
lemma derivedPullbackDQCohAdj_counit_app_hom (K : (DQCoh X).FullSubcategory) :
    (f.derivedPullbackDQCohAdj.counit.app K).hom = f.derivedPullbackAdj.counit.app K.obj := by
  simp [derivedPullbackDQCohAdj]

/-- The forward adjunction bijection computes on the underlying morphism. -/
@[simp]
lemma derivedPullbackDQCohAdj_homEquiv_apply_hom
    {K : (DQCoh Y).FullSubcategory} {M : (DQCoh X).FullSubcategory}
    (φ : f.derivedPullbackDQCoh.obj K ⟶ M) :
    (f.derivedPullbackDQCohAdj.homEquiv K M φ).hom =
      f.derivedPullbackAdj.homEquiv K.obj M.obj φ.hom := by
  simp [derivedPullbackDQCohAdj]

/-- The inverse adjunction bijection computes on the underlying morphism. -/
@[simp]
lemma derivedPullbackDQCohAdj_homEquiv_symm_apply_hom
    {K : (DQCoh Y).FullSubcategory} {M : (DQCoh X).FullSubcategory}
    (φ : K ⟶ f.totalDirectImageDQCoh.obj M) :
    ((f.derivedPullbackDQCohAdj.homEquiv K M).symm φ).hom =
      (f.derivedPullbackAdj.homEquiv K.obj M.obj).symm φ.hom := by
  simp [derivedPullbackDQCohAdj]

end AlgebraicGeometry.Scheme.Hom
