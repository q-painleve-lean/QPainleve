/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Modules.Sections

/-! # Restriction of degree-zero cohomology in coordinates over the base -/

public noncomputable section

open CategoryTheory Function LinearMap AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M : X.Modules} {W : Type*}
    [AddCommGroup W] [Module R W]

/-- The value of a degree-zero class on an open in the chosen coordinates. -/
def cohomologyZeroRestriction {A : X.Opens} (a : W ≃ₗ[R] Γ(M, A)) :
    Cohomology M 0 →ₗ[R] W :=
  a.symm.toLinearMap ∘ₗ
    (((sectionsBasePresheafFunctor R).obj M).map A.leTop.op).hom ∘ₗ
    ((cohomologyZeroBaseLinearEquiv R X M).trans
      (globalSectionsLinearEquivSectionsBaseTop R M)).toLinearMap

@[simp] theorem cohomologyZeroRestriction_apply {A : X.Opens} (a : W ≃ₗ[R] Γ(M, A))
    (x : Cohomology M 0) :
    cohomologyZeroRestriction a x = a.symm (M.presheaf.map A.leTop.op
      (cohomologyZeroEquiv M x)) := by
  change a.symm ((((sectionsBasePresheafFunctor R).obj M).map A.leTop.op).hom
    (globalSectionsLinearEquivSectionsBaseTop R M (cohomologyZeroBaseLinearEquiv R X M x))) = _
  rw [cohomologyZeroBaseLinearEquiv_apply, globalSectionsLinearEquivSectionsBaseTop_apply,
    sectionsBasePresheafFunctor_obj_map_hom_apply]

/-- Restriction detects degree-zero classes exactly when it detects global sections. -/
theorem cohomologyZeroRestriction_injective_iff {A : X.Opens} (a : W ≃ₗ[R] Γ(M, A)) :
    Injective (cohomologyZeroRestriction a) ↔ Injective (M.presheaf.map A.leTop.op) := by
  rw [show ⇑(cohomologyZeroRestriction a) =
      a.symm ∘ (M.presheaf.map A.leTop.op) ∘ (cohomologyZeroEquiv M) from
      funext (cohomologyZeroRestriction_apply a),
    a.symm.injective.of_comp_iff,
    Function.Injective.of_comp_iff' _ (cohomologyZeroEquiv M).bijective]

end TauCeti.AlgebraicGeometry
