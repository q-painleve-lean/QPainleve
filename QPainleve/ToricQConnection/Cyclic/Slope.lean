/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Step
public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.Basic
public import QPainleve.RingTheory.LaurentSeries.Rescale.Coordinate
public import TauCeti.Algebra.Module.ProjectiveLattice
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Finite

/-! # The slope of a cyclic projective lattice -/

public section

open scoped LaurentSeries PowerSeries Pointwise
open QPainleve.LaurentSeries TauCeti.LaurentSeries TauCeti Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]

local instance : IsScalarTower R R⸨X⸩ M := .to₁₃₄ R R⟦X⟧ R⸨X⸩ M

namespace QPainleve.ToricQConnection.HasCyclicStep

variable {p : Rˣ} {F : M ≃ₗ[R] M} {m : ℕ} {a u v : ℤ}
    {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}
    (c : HasCyclicStep (coordinate R M) F m a u v (L.toSubmodule.restrictScalars R))

include c in
/-- The projective lattice witnesses the slope on the punctured factor. -/
theorem hasLatticeSlope (hm : 0 < m)
    (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale p c • F x) :
    QPainleve.LaurentSeries.HasLatticeSlope R F ((a : ℚ) / m) := by
  have hc := IsAdicComplete.of_finite_projective (Ideal.span {(PowerSeries.X : R⟦X⟧)})
    L.toSubmodule
  refine QPainleve.LaurentSeries.HasLatticeSlope.of_rescale hm L.fg hc.toIsHausdorff
    L.span_eq_top hF ?_
  have e := c.turn
  rw [mul_smul, zpow_neg, inv_smul_eq_iff, zpow_natCast] at e
  have he := congrArg (fun U : Submodule R M ↦ (U : Set M)) e
  change (⇑(F ^ m)) '' (L.toSubmodule : Set M) =
    (⇑(coordinate R M ^ a)) '' (L.toSubmodule : Set M) at he
  rw [FunLike.coe_pow_eq_iterate, show ⇑(coordinate R M ^ a) = fun x ↦ (unitX : R⸨X⸩ˣ) ^ a • x from
    funext (coordinate_zpow_apply a)] at he
  exact he

end QPainleve.ToricQConnection.HasCyclicStep
