/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Stalk.Linear
public import TauCeti.AlgebraicGeometry.Modules.Linear
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk

/-! # Base scalars on stalk maps -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {M N : X.Modules}

/-- Taking the stalk sends the action of a base scalar on a morphism to multiplication
by its image in the local ring. -/
@[simp] theorem Hom.stalkₗ_smul (r : R) (φ : M ⟶ N) (x : X) :
    (r • φ).stalkₗ x = algebraMap R (X.presheaf.stalk x) r • φ.stalkₗ x := by
  ext m
  obtain ⟨U, hx, s, rfl⟩ := M.presheaf.exists_germ_eq m
  rw [smul_eq_comp_globalSectionsSmul, Hom.stalkₗ_germ, LinearMap.smul_apply, Hom.stalkₗ_germ,
    Hom.comp_app, ConcreteCategory.comp_apply, globalSectionsSmul_app_apply, N.germ_smul,
    X.presheaf.germ_res_apply, algebraMap_stalk_eq_baseRingToStalk, baseRingToStalk_apply]

end AlgebraicGeometry.Scheme.Modules
