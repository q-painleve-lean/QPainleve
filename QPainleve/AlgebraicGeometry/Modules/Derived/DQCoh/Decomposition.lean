/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.DQCoh.PullbackAdjunction
public import QPainleve.CategoryTheory.Triangulated.Localization.Adjunction
import QPainleve.CategoryTheory.Triangulated.Orthogonal.Adjunction
import QPainleve.CategoryTheory.Triangulated.ExtensionProduct.Adjunction

/-! # Semiorthogonal decomposition on quasi-coherent complexes -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f]

/-- The right orthogonal to the pullback image consists of the objects with zero
derived direct image, even without full faithfulness. -/
theorem rightOrthogonal_essImage_derivedPullbackDQCoh :
    f.derivedPullbackDQCoh.essImage.rightOrthogonal = f.totalDirectImageDQCoh.kernel := by
  ext K
  exact f.derivedPullbackDQCohAdj.rightOrthogonal_essImage_iff K

variable (h : IsIso (f.derivedPullbackAdj.unit.app
  ((singleFunctor Y.Modules 0).obj (𝟙_ Y.Modules))))

include h in
/-- Direct image realizes the quasi-coherent derived category of the base as the
Verdier quotient by its kernel. -/
theorem isLocalization_totalDirectImageDQCoh :
    f.totalDirectImageDQCoh.IsLocalization f.totalDirectImageDQCoh.kernel.trW := by
  obtain ⟨hl⟩ := f.fullyFaithful_derivedPullbackDQCoh_iff.mpr h
  have := hl.full
  have := hl.faithful
  exact f.derivedPullbackDQCohAdj.isLocalization_rightAdjoint_trW_kernel

include h in
/-- Every quasi-coherent complex admits a triangle with a pullback as first term
and an object killed by direct image as third term. -/
theorem extensionProduct_essImage_derivedPullbackDQCoh_kernel_eq_top :
    f.derivedPullbackDQCoh.essImage.extensionProduct f.totalDirectImageDQCoh.kernel = ⊤ := by
  obtain ⟨hl⟩ := f.fullyFaithful_derivedPullbackDQCoh_iff.mpr h
  have := hl.full
  have := hl.faithful
  exact f.derivedPullbackDQCohAdj.extensionProduct_essImage_kernel_eq_top

include h in
/-- An unbounded quasi-coherent complex descends exactly when it is left orthogonal
to the kernel of direct image. -/
theorem essImage_derivedPullbackDQCoh_eq_leftOrthogonal_kernel :
    f.derivedPullbackDQCoh.essImage = f.totalDirectImageDQCoh.kernel.leftOrthogonal := by
  obtain ⟨hl⟩ := f.fullyFaithful_derivedPullbackDQCoh_iff.mpr h
  have := hl.full
  have := hl.faithful
  exact f.derivedPullbackDQCohAdj.essImage_eq_leftOrthogonal_kernel

end AlgebraicGeometry.Scheme.Hom
