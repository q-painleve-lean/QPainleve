/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Adjunction
public import TauCeti.CategoryTheory.Linear.FunctorCategory
public import TauCeti.AlgebraicGeometry.Modules.Linear
public import TauCeti.CategoryTheory.Adjunction.Linear

/-! # Linearity of base sections and their left adjoint -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

instance sectionsBasePresheafFunctor_linear :
    (sectionsBasePresheafFunctor R (X := X)).Linear R where
  map_smul {M N} f r := by
    rw [smul_eq_comp_globalSectionsSmul, Functor.map_comp,
      sectionsBasePresheafFunctor_map_globalSectionsSmul, Linear.comp_smul, Category.comp_id]

instance pullbackTilde_linear : (pullbackTilde R X).Linear R :=
  (pullbackTildeAdjunction R X).left_adjoint_linear R

end AlgebraicGeometry.Scheme.Modules
