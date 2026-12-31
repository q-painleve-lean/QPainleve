/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Dual.Prod

/-! # The row space of a pair of linear maps -/

public section

open Module

namespace LinearMap

/-- The equations of a column generate the sum of the two row spaces. -/
theorem range_dualMap_prod {R M N P : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] (f : M →ₗ[R] N) (g : M →ₗ[R] P) :
    range (f.prod g).dualMap = range f.dualMap ⊔ range g.dualMap := by
  rw [← range_comp_of_range_eq_top (f.prod g).dualMap
    (dualProdDualEquivDual R N P).range, dualMap_prod_comp_dualProdDualEquivDual,
    range_coprod]

end LinearMap
