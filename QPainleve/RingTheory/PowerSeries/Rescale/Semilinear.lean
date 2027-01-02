/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.PowerSeries.Rescale

/-! # Semilinearity from the action of the power series variable -/

public section

open scoped PowerSeries Pointwise
open PowerSeries Submodule

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [IsScalarTower R R⟦X⟧ M] [AddCommGroup N] [Module R N] [Module R⟦X⟧ N]
    [IsScalarTower R R⟦X⟧ N]

/-- Over a separated target, intertwining the action of `X` up to a scalar
forces semilinearity for the corresponding rescaling. No continuity
assumption, invertibility of the scalar or completeness is needed. -/
theorem map_powerSeries_smul_of_X_smul (f : M →ₗ[R] N) {b : R}
    (hX : ∀ x, f ((X : R⟦X⟧) • x) = b • (X : R⟦X⟧) • f x)
    (hs : IsHausdorff (Ideal.span {(X : R⟦X⟧)}) N) (s : R⟦X⟧) (x : M) :
    f (s • x) = rescale b s • f x := by
  rw [← sub_eq_zero, ← Submodule.mem_bot (R := R⟦X⟧),
    ← hs.iInf_pow_smul_top_eq_bot_of_span_singleton, mem_iInf]
  intro n
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    obtain ⟨t, r, rfl⟩ : ∃ t : R⟦X⟧, ∃ r : R, s = X * t + C r :=
      ⟨_, _, eq_X_mul_shift_add_const s⟩
    rw [add_smul, f.map_add, map_add, add_smul, rescale_C, ← PowerSeries.algebraMap_eq,
      IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul, f.map_smul,
      add_sub_add_right_eq_sub, mul_smul, hX, map_mul, rescale_X, mul_smul, mul_smul,
      ← PowerSeries.algebraMap_eq, IsScalarTower.algebraMap_smul, ← smul_sub, ← smul_sub,
      pow_succ', mul_smul]
    exact Submodule.smul_of_tower_mem _ b (smul_mem_pointwise_smul _ _ _ (ih t))

end LinearMap
