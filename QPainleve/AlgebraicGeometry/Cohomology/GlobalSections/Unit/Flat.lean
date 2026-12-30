/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Unit.Basic
public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Flat

/-! # Structure-sheaf representability and the flat derived adjunction -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
    [Flat (X ↘ Spec (.of R))]

local notation "E" => (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (𝟙_ X.Modules))

/-- The mate of a map from the structure sheaf under the flat derived adjunction
is the projective comparison used to represent derived global sections. -/
theorem derivedPullbackTildeAdjunction_homEquiv_singleSelf {K : DerivedCategory X.Modules}
    (f : E ⟶ K) :
    (derivedPullbackTildeAdjunction R X).homEquiv _ _
      ((derivedPullbackTildeSingleSelfIso R X 0).hom ≫ f) =
    (pullbackTildeAdjunction R X).singleHomRightDerivedFunctorEquiv R (ModuleCat.of R R) 0 K
      ((singleFunctor X.Modules 0).map (pullbackTildeSelfIso R X).hom ≫ f) := by
  rw [derivedPullbackTildeSingleSelfIso_hom, Category.assoc,
    Adjunction.singleHomRightDerivedFunctorEquiv_eq_homEquiv]

/-- On a flat scheme, the graded comparison evaluates the derived mate at one
after commuting derived global sections with the shift. -/
theorem unitHomShiftLinearEquivHomologyDerivedGlobalSections_eq_homEquiv
    (K : DerivedCategory X.Modules) (n : ℤ) (f : E ⟶ K⟦n⟧) :
    unitHomShiftLinearEquivHomologyDerivedGlobalSections R K n f =
      homFromRegularShiftLinearEquiv R ((derivedGlobalSections R X).obj K) n
        ((derivedPullbackTildeAdjunction R X).homEquiv _ _
          ((derivedPullbackTildeSingleSelfIso R X 0).hom ≫ f) ≫
          ((derivedGlobalSections R X).commShiftIso n).hom.app K) := by
  rw [derivedPullbackTildeAdjunction_homEquiv_singleSelf,
    unitHomShiftLinearEquivHomologyDerivedGlobalSections_apply]

end AlgebraicGeometry.Scheme.Modules
