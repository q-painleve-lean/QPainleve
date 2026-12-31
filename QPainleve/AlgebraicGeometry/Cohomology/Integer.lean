/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Integer
public import TauCeti.AlgebraicGeometry.Modules.Linear

/-! # Linearity of the cohomology functor over the base ring -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

instance (i : ℤ) : (integerCoherentCohomologyFunctor R X i).Linear R where
  map_smul f r := by
    rw [smul_eq_comp_globalSectionsSmul, Functor.map_comp,
      integerCoherentCohomologyFunctor_map_globalSectionsSmul, Linear.comp_smul, Category.comp_id]

/-- Passing from a sheaf map to its action on cohomology is linear
in the map, in every degree. -/
def cohomologyMapBaseLinearHom (M N : X.Modules) (n : ℕ) :
    (M ⟶ N) →ₗ[R] Cohomology M n →ₗ[R] Cohomology N n :=
  ModuleCat.homLinearEquiv.toLinearMap.comp
    ((integerCoherentCohomologyFunctor R X n).mapLinearMap R)

@[simp]
theorem cohomologyMapBaseLinearHom_apply {M N : X.Modules} (n : ℕ) (f : M ⟶ N) :
    cohomologyMapBaseLinearHom R X M N n f = cohomologyMapBaseLinear R X f n :=
  integerCoherentCohomologyFunctor_map_hom_natCast R X f n

end AlgebraicGeometry.Scheme.Modules
