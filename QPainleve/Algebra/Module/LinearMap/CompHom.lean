/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import TauCeti.Algebra.Module.LinearMap.CompHom

/-! # Preimages along linear maps promoted to semilinear maps -/

public section

namespace Submodule

/-- Taking the preimage along a linear map promoted to a semilinear map agrees
with taking the preimage of the scalar-restricted submodule. -/
@[simp] theorem comap_toSemilinearMapOfCompHom {R S P M : Type*}
    [Semiring R] [Semiring S] {σ : R →+* S} [SMul R S]
    [AddCommMonoid P] [Module R P] [AddCommMonoid M] [Module S M] [Module R M]
    [IsScalarTower R S M] (Q : Submodule S M)
    (g : P →ₗ[R] M) (hM : ∀ (a : R) (m : M), a • m = σ a • m) :
    Q.comap (g.toSemilinearMapOfCompHom hM) = (Q.restrictScalars R).comap g := by
  ext x
  simp

end Submodule
