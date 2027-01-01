/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Dual.Lemmas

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

/-- The equations of a column generate the sum of the two row spaces. -/
theorem range_dualMap_prod {R M N P : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] (f : M →ₗ[R] N) (g : M →ₗ[R] P) :
    range (f.prod g).dualMap = range f.dualMap ⊔ range g.dualMap := by
  rw [← range_comp_of_range_eq_top (f.prod g).dualMap
    (dualProdDualEquivDual R N P).range, dualMap_prod_comp_dualProdDualEquivDual,
    range_coprod]

open Submodule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The dual image of a finite system of forms is their span. -/
theorem range_dualMap_pi_eq_span {ι : Type*} [Finite ι] (g : ι → Dual R M) :
    range (pi g).dualMap = span R (Set.range g) := by
  rw [range_eq_map, ← Module.Dual.span_range_proj (R := R) (ι := ι), map_span, ← Set.range_comp]
  rfl

end LinearMap
