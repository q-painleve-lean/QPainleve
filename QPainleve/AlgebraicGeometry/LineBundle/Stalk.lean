/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Stalk.Linear

/-! # Isomorphisms between free stalks of rank one -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

open Modules

variable {X : Scheme.{u}}

namespace Modules.Hom

/-- A surjection between free stalks of rank one is an isomorphism. -/
theorem isIso_linearStalkFunctor_map_of_epi
    {M N : X.Modules} (φ : M ⟶ N) {x : X}
    (eM : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] M.presheaf.stalk x)
    (eN : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] N.presheaf.stalk x)
    [Epi ((linearStalkFunctor x).map φ)] :
    IsIso ((linearStalkFunctor x).map φ) := by
  have := Module.Finite.equiv eN
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact OrzechProperty.bijective_of_surjective_of_injective
    (eM.symm.trans eN).toLinearMap ((linearStalkFunctor x).map φ).hom
    (eM.symm.trans eN).injective ((ModuleCat.epi_iff_surjective _).mp inferInstance)

end Modules.Hom

end AlgebraicGeometry.Scheme
