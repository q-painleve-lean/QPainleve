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
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Expansion
import QPainleve.RingTheory.Nakayama.Action
import TauCeti.RingTheory.PowerSeries.Jacobson

/-! # First-quotient approximation for a cyclic step -/

public section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule LinearEquiv

namespace QPainleve.ToricQConnection

variable {R W M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {m : ℕ} {a u v : ℤ} {p : Rˣ} {F : M ≃ₗ[R] M}

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

local notation "z" => coordinate R M
local notation "T" => (z ^ u * F ^ v)

section

variable [AddCommMonoid W] [Module R W] {f : W →ₗ[R] M}

/-- Spanning the punctured factor already gives surjectivity on
the first cyclic quotient, even for a noninjective expansion. -/
theorem HasCyclicStep.step_sup_range_eq_top {U : Submodule R⟦X⟧ M}
    (c : HasCyclicStep z F m a u v (U.restrictScalars R)) (hm : 0 < m)
    (hF : F * z = smulOfUnit p * z * F) (hU : span R⸨X⸩ (U : Set M) = ⊤)
    (hz : z • f.range = f.range) (hf : span R⸨X⸩ (Set.range f) = ⊤) :
    T • U.restrictScalars R ⊔ f.range = ⊤ := by
  have h := c.antitone (show (1 : ℤ) ≤ m by omega)
  change T ^ (m : ℤ) • U.restrictScalars R ≤ T ^ (1 : ℤ) • U.restrictScalars R at h
  rw [zpow_natCast, c.period (smulOfUnit_commute p z) (smulOfUnit_commute p F)
    hF (smulOfUnit_smul p _), zpow_one] at h
  exact eq_top_mono (sup_le_sup_right h _)
    (LinearMap.smul_restrictScalars_sup_range_eq_top_of_span_eq_top
      (f.coordinate_smul_range_eq_iff.mp hz) hf hU hz.le)

/-- Approximation on the first cyclic quotient forces spanning on the punctured
factor. Only forward stability under the cyclic step is needed. -/
theorem HasCyclicStep.span_range_eq_top {U : Submodule R⟦X⟧ M}
    (c : HasCyclicStep z F m a u v (U.restrictScalars R))
    (hF : F * z = smulOfUnit p * z * F) (hfg : U.FG) (hU : span R⸨X⸩ (U : Set M) = ⊤)
    (ht : T • f.range ≤ f.range)
    (hd : U.restrictScalars R ≤ T • U.restrictScalars R ⊔ f.range) :
    span R⸨X⸩ (Set.range f) = ⊤ := by
  have hp : T ^ m • U.restrictScalars R ≤ (Ring.jacobson R⟦X⟧ • U).restrictScalars R := by
    rw [c.period (smulOfUnit_commute p z) (smulOfUnit_commute p F) hF (smulOfUnit_smul p _)]
    intro x hx
    rw [← SetLike.mem_coe, Submodule.coe_coordinate_smul] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    change (unitX : R⸨X⸩ˣ) • y ∈ Ring.jacobson R⟦X⟧ • U
    rw [← coordinate_apply, coordinate_apply_eq_X_smul]
    exact smul_mem_smul (PowerSeries.mem_jacobson_iff.mpr (by simp)) hy
  have hl := hfg.le_span_of_le_smul_sup hd ht hp
  have h := span_mono (R := R⸨X⸩) (SetLike.coe_subset_coe.mpr hl)
  rw [span_span_of_tower, hU, LinearMap.coe_range] at h
  exact top_unique h

variable {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}

local notation "P" => L.toSubmodule.restrictScalars R

/-- Stability under both generators turns first-step approximation into spanning. -/
theorem HasCyclicStep.span_range_of_stable_generators (c : HasCyclicStep z F m a u v P)
    (hF : F * z = smulOfUnit p * z * F)
    (hz : z • f.range = f.range) (hy : F • f.range = f.range) (hd : P ≤ T • P ⊔ f.range) :
    span R⸨X⸩ (Set.range f) = ⊤ :=
  c.span_range_eq_top hF L.fg L.span_eq_top
    (MulAction.ordered_zpow_smul_eq_self hz hy u v).le hd

end

end QPainleve.ToricQConnection
