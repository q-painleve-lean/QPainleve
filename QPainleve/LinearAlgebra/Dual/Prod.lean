/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Prod.Pi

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

open Submodule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The dual image of a finite system of forms is their span. -/
theorem range_dualMap_pi_eq_span {ι : Type*} [Finite ι] (g : ι → Dual R M) :
    range (pi g).dualMap = span R (Set.range g) := by
  let f : M →ₗ[R] R := 0
  have he := range_dualMap_prod_pi f g
  simp only [f, span_singleton_eq_bot.mpr rfl, bot_sup_eq, range_dualMap_dual_eq_span_singleton,
    ← span_range_eq_iSup] at he
  rw [← he]
  apply le_antisymm
  · simpa only [dualMap_comp_dualMap] using!
      range_comp_le_range (snd R R (ι → R)).dualMap (f.prod (pi g)).dualMap
  · rw [show (0 : M →ₗ[R] R).prod (pi g) = (inr R R (ι → R)).comp (pi g) from rfl,
      ← dualMap_comp_dualMap]
    exact
      range_comp_le_range (inr R R (ι → R)).dualMap (pi g).dualMap

end LinearMap
