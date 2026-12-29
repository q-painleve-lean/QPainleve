/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Stalk.Linear

/-! # Isomorphisms from surjections onto finite stalks -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

open Modules

variable {X : Scheme.{u}}

namespace Modules.Hom

/-- A surjection onto a finite stalk is an isomorphism if the source stalk also embeds
into the target stalk. -/
theorem isIso_linearStalkFunctor_map_of_epi
    {M N : X.Modules} (φ : M ⟶ N) {x : X}
    [Module.Finite (X.presheaf.stalk x) (N.presheaf.stalk x)]
    (i : M.presheaf.stalk x →ₗ[X.presheaf.stalk x] N.presheaf.stalk x)
    (hi : Function.Injective i)
    [Epi ((linearStalkFunctor x).map φ)] :
    IsIso ((linearStalkFunctor x).map φ) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact OrzechProperty.bijective_of_surjective_of_injective
    i ((linearStalkFunctor x).map φ).hom
    hi ((ModuleCat.epi_iff_surjective _).mp inferInstance)

end Modules.Hom

end AlgebraicGeometry.Scheme
