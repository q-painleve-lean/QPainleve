/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Approximation
import Mathlib.Algebra.Pointwise.Stabilizer

/-! # Recognizing a Laurent polynomial submodule by the local variable -/

public section

open scoped LaurentSeries LaurentPolynomial Pointwise
open LaurentPolynomial TauCeti.LaurentSeries

namespace Submodule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Module R⸨X⸩ M] [Module R[T;T⁻¹] M]
    [IsScalarTower R[T;T⁻¹] R⸨X⸩ M] [IsScalarTower R R[T;T⁻¹] M]

/-- An additive space of expansions is a Laurent polynomial submodule
exactly when multiplication by the local variable maps it onto itself. -/
theorem exists_restrictScalars_laurentPolynomial_iff (P : Submodule R M) :
    (∃ Q : Submodule R[T;T⁻¹] M, Q.restrictScalars R = P) ↔
      (unitX : R⸨X⸩ˣ) • (P : Set M) = P := by
  constructor
  · rintro ⟨Q, rfl⟩
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    constructor
    · intro hx
      simpa using unitX_zpow_smul_mem (Q := Q) hx 1
    · intro hx
      simpa using unitX_zpow_smul_mem (Q := Q) hx (-1)
  · intro h
    refine ⟨{ P.toAddSubmonoid with smul_mem' := ?_ }, rfl⟩
    intro a x hx
    change a • x ∈ P
    induction a using LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [add_smul]; exact P.add_mem ha hb
    | C_mul_T n a =>
      rw [mul_smul, TauCeti.laurentPolynomialC_smul,
        ← algebraMap_smul R⸨X⸩ (T n : R[T;T⁻¹]),
        algebraMap_eq_toLaurentSeries, toLaurentSeries_T, ← val_unitX_zpow]
      apply P.smul_mem
      exact (MulAction.mem_stabilizer_set.mp
        (Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.mpr h) n) x).mpr hx

end Submodule
