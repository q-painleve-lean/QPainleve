/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Cyclic.Coefficient
public import QPainleve.Algebra.Module.Filtration.Vanishing

/-! # The exhaustive and separated degree filtration of a cyclic block -/

public section

open LinearMap (vanishingStep)
open TauCeti.LaurentSeries (unitX exists_forall_mem_lattice)
open scoped LaurentSeries

namespace QPainleve.LaurentSeries

variable {R : Type*} [CommSemiring R] {m : ℕ} [NeZero m]
local notation "V" => (ZMod m → R⸨X⸩)

/-- The signed coordinate power translates the full filtration. -/
theorem unitX_smul_mem_step_iff (s k : ℤ) (x : V) :
    (unitX ^ k : R⸨X⸩ˣ) • x ∈ vanishingStep (degreeCoeff R m) (s + m * k) ↔
      x ∈ vanishingStep (degreeCoeff R m) s := by
  refine LinearMap.mem_vanishingStep_shift (degreeCoeff R m) (b := m * k)
    (T := Algebra.lsmul R R V (unitX ^ k : R⸨X⸩ˣ).val) ?_ s x
  intro i y
  rw [← degreeCoeff_unitX (i - m * k) k y, sub_add_cancel]
  rfl

/-- The residue filtration is separated, even with nilpotents in the base. -/
theorem iInf_step_eq_bot (R : Type*) [CommSemiring R] (m : ℕ) [NeZero m] :
    ⨅ s, vanishingStep (degreeCoeff R m) s = ⊥ := by
  rw [LinearMap.iInf_vanishingStep, Submodule.eq_bot_iff]
  intro x hx
  change x = 0
  apply degreeCoeff_ext
  intro s
  rw [map_zero]
  exact (Submodule.mem_iInf _).mp hx s

/-- Every finite family of Laurent series has a common lower degree bound. -/
theorem iSup_step_eq_top (R : Type*) [CommSemiring R] (m : ℕ) [NeZero m] :
    ⨆ s, vanishingStep (degreeCoeff R m) s = ⊤ := by
  rw [LinearMap.iSup_vanishingStep_eq_top_iff]
  intro x
  obtain ⟨N, hN⟩ := exists_forall_mem_lattice R x
  refine ⟨m * N, fun s hs ↦ le_of_not_gt fun h ↦ hs ?_⟩
  change degreeCoeff R m s x = 0
  exact degreeCoeff_eq_zero_of_mem_lattice hN h

end QPainleve.LaurentSeries
