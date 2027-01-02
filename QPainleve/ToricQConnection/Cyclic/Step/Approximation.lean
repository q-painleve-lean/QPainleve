/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Step.Basic
public import QPainleve.RingTheory.LaurentSeries.Rescale.Coordinate
public import QPainleve.RingTheory.LaurentSeries.ScalarTower
public import TauCeti.Algebra.Module.ProjectiveLattice
import QPainleve.Algebra.Group.Action.Pow
import QPainleve.Algebra.Module.Submodule.Pointwise
import QPainleve.RingTheory.Nakayama.Action
import TauCeti.RingTheory.PowerSeries.Jacobson

/-! # First-quotient approximation for a cyclic step -/

public section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule LinearEquiv

namespace QPainleve.ToricQConnection

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {m : ℕ} {a u v : ℤ} {p : Rˣ} {F : M ≃ₗ[R] M}

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

local notation "z" => coordinate R M
local notation "T" => (z ^ u * F ^ v)

section

/-- Approximation on the first cyclic quotient forces the power series span
to contain the entire step, without needing `U` to span `M` over Laurent series.
Only forward stability under the cyclic step is needed. -/
theorem HasCyclicStep.le_span_powerSeries {U : Submodule R⟦X⟧ M}
    (c : HasCyclicStep z F m a u v (U.restrictScalars R))
    (hF : F * z = smulOfUnit p * z * F) (hfg : U.FG)
    {Q : Submodule R M} (ht : T • Q ≤ Q)
    (hd : U.restrictScalars R ≤ T • U.restrictScalars R ⊔ Q) :
    U ≤ span R⟦X⟧ (Q : Set M) := by
  have hp : T ^ m • U.restrictScalars R ≤ (Ring.jacobson R⟦X⟧ • U).restrictScalars R := by
    rw [c.period (smulOfUnit_commute p z) (smulOfUnit_commute p F) hF (smulOfUnit_smul p _),
      smul_restrictScalars_of_forall z (PowerSeries.X : R⟦X⟧) coordinate_apply_eq_X_smul,
      restrictScalars_le, ← ideal_span_singleton_smul]
    exact smul_mono_left ((Ideal.span_singleton_le_iff_mem _).mpr
      (PowerSeries.mem_jacobson_iff.mpr (by simp)))
  exact hfg.le_span_of_le_smul_sup hd ht hp

/-- Approximation on the first cyclic quotient forces spanning on the punctured
factor. Only forward stability under the cyclic step is needed. -/
theorem HasCyclicStep.span_eq_top {U : Submodule R⟦X⟧ M}
    (c : HasCyclicStep z F m a u v (U.restrictScalars R))
    (hF : F * z = smulOfUnit p * z * F) (hfg : U.FG) (hU : span R⸨X⸩ (U : Set M) = ⊤)
    {Q : Submodule R M} (ht : T • Q ≤ Q)
    (hd : U.restrictScalars R ≤ T • U.restrictScalars R ⊔ Q) :
    span R⸨X⸩ (Q : Set M) = ⊤ := by
  have h := span_mono (R := R⸨X⸩) (SetLike.coe_subset_coe.mpr (c.le_span_powerSeries hF hfg ht hd))
  rw [span_span_of_tower, hU] at h
  exact top_unique h

variable {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}

local notation "P" => L.toSubmodule.restrictScalars R

/-- Stability under both generators turns first-step approximation into spanning. -/
theorem HasCyclicStep.span_eq_top_of_stable_generators (c : HasCyclicStep z F m a u v P)
    (hF : F * z = smulOfUnit p * z * F)
    {Q : Submodule R M} (hz : z • Q = Q) (hy : F • Q = Q) (hd : P ≤ T • P ⊔ Q) :
    span R⸨X⸩ (Q : Set M) = ⊤ :=
  c.span_eq_top hF L.fg L.span_eq_top
    (MulAction.ordered_zpow_smul_eq_self hz hy u v).le hd

end

end QPainleve.ToricQConnection
