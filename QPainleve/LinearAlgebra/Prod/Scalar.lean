/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.RingTheory.Length

/-! # Duality and ranges for linear maps with scalar blocks -/

public section

open scoped Pointwise
open Module Submodule

namespace LinearMap

/-- Dualizing a column gives the row of the two dual maps. -/
theorem dualMap_prod_comp_dualProdDualEquivDual {R M N P : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] (f : M →ₗ[R] N) (g : M →ₗ[R] P) :
    (f.prod g).dualMap ∘ₗ (dualProdDualEquivDual R N P).toLinearMap =
      f.dualMap.coprod g.dualMap :=
  rfl

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) (c : R)

private theorem range_smul_id :
    range (c • (id : M →ₗ[R] M)) = (Ideal.span {c} : Ideal R) • (⊤ : Submodule R M) := by
  change range (lsmul R M c) = _
  exact (TauCeti.range_lsmul_eq_smul_top c).trans (ideal_span_singleton_smul c ⊤).symm

/-- Adding a scalar identity block to the row adds c times the target. -/
theorem range_coprod_smul_id :
    range ((c • id).coprod f) = range f ⊔ (Ideal.span {c} : Ideal R) • ⊤ := by
  rw [range_coprod, range_smul_id, sup_comm]

/-- Transposing the column gives the row of the dual map and the scalar. -/
theorem range_dualMap_prod_smul_id :
    range (f.prod (c • id)).dualMap = range f.dualMap ⊔ (Ideal.span {c} : Ideal R) • ⊤ := by
  rw [← range_comp_of_range_eq_top (f.prod (c • id)).dualMap
    (dualProdDualEquivDual R N M).range, dualMap_prod_comp_dualProdDualEquivDual,
    range_coprod, ← range_smul_id]
  congr 2
  ext g x
  simp

end LinearMap
