/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The dual of a column of linear maps -/

public section

open Module

namespace LinearMap

/-- Dualizing a column gives the row of the two dual maps. -/
theorem dualMap_prod_comp_dualProdDualEquivDual {R M N P : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] (f : M →ₗ[R] N) (g : M →ₗ[R] P) :
    (f.prod g).dualMap ∘ₗ (dualProdDualEquivDual R N P).toLinearMap =
      f.dualMap.coprod g.dualMap :=
  rfl

end LinearMap
