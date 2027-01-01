/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.Basic
public import QPainleve.RingTheory.LaurentSeries.Rescale.Coordinate
public import TauCeti.Algebra.Module.ProjectiveLattice
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Finite

/-! # The slope of a cyclic projective lattice -/

public section

open scoped LaurentSeries PowerSeries Pointwise
open QPainleve.LaurentSeries TauCeti.LaurentSeries TauCeti Submodule

/-- Restricting Laurent scalars through power series agrees with the coefficient action. -/
local instance QPainleve.LaurentSeries.isScalarTower_of_powerSeries {R M : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [Module R⟦X⟧ M] [Module R⸨X⸩ M]
    [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M] : IsScalarTower R R⸨X⸩ M :=
  .to₁₃₄ R R⟦X⟧ R⸨X⸩ M

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]

namespace QPainleve.LaurentSeries.HasLatticeSlope

variable {p : Rˣ} {F : M ≃ₗ[R] M} {m : ℕ} {a : ℤ}
    {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}

/-- Invariance under one turn witnesses the slope on the punctured
factor. The period need not be primitive. -/
theorem of_projectiveLattice_turn (hm : 0 < m)
    (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale p c • F x)
    (e : (coordinate R M ^ (-a) * F ^ (m : ℤ)) • L.toSubmodule.restrictScalars R =
      L.toSubmodule.restrictScalars R) :
    HasLatticeSlope R F ((a : ℚ) / m) := by
  have hc := IsAdicComplete.of_finite_projective (Ideal.span {(PowerSeries.X : R⟦X⟧)})
    L.toSubmodule
  refine of_rescale hm L.fg hc.toIsHausdorff
    L.span_eq_top hF ?_
  rw [mul_smul, zpow_neg, inv_smul_eq_iff, zpow_natCast] at e
  have he := congrArg (fun U : Submodule R M ↦ (U : Set M)) e
  change (⇑(F ^ m)) '' (L.toSubmodule : Set M) =
    (⇑(coordinate R M ^ a)) '' (L.toSubmodule : Set M) at he
  rw [FunLike.coe_pow_eq_iterate, show ⇑(coordinate R M ^ a) = fun x ↦ (unitX : R⸨X⸩ˣ) ^ a • x from
    funext (coordinate_zpow_apply a)] at he
  exact he

end QPainleve.LaurentSeries.HasLatticeSlope
