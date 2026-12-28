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
open TauCeti.LaurentSeries
open scoped LaurentSeries

namespace QPainleve.LaurentSeries

variable {R : Type*} [Semiring R] {m : ℕ} [NeZero m]
local notation "V" => (ZMod m → R⸨X⸩)

/-- The cutoff at cyclic degree s is the weighted Laurent lattice at s/m.
Component i carries fractional weight i/m. -/
theorem vanishingStep_degreeCoeff_eq_weightedLattice (R : Type*) [Semiring R]
    (m : ℕ) [NeZero m] (s : ℤ) :
    vanishingStep (degreeCoeff R m) s =
      weightedLattice R R (fun i : ZMod m ↦ (i.val : ℚ) / m) ((s : ℚ) / m) := by
  have hm : 0 < (m : ℚ) := by exact_mod_cast NeZero.pos m
  have h (i : ZMod m) (k : ℤ) :
      (k : ℚ) + (i.val : ℚ) / m < (s : ℚ) / m ↔ (i.val : ℤ) + m * k < s := by
    field_simp
    rw [add_comm, mul_comm]
    exact_mod_cast Iff.rfl
  ext x
  rw [LinearMap.mem_vanishingStep, mem_weightedLattice_iff]
  simp only [h, ← degreeCoeff_val_add_mul]
  refine ⟨fun hx i k hk ↦ hx _ hk, fun hx j hj ↦ ?_⟩
  have he : ((j : ZMod m).val : ℤ) + m * (j / m) = j := by
    rw [ZMod.val_intCast, Int.emod_add_mul_ediv]
  simpa only [he] using hx (j : ZMod m) (j / m) (by rwa [he])

/-- At multiples of the period every coordinate has the same lattice cutoff. -/
theorem mem_step_mul_iff (N : ℤ) (x : V) :
    x ∈ vanishingStep (degreeCoeff R m) (m * N) ↔ ∀ i, x i ∈ lattice R R N := by
  rw [LinearMap.mem_vanishingStep]
  refine ⟨fun h i ↦ mem_lattice_iff.mpr fun k hk ↦ ?_, fun h n hn ↦
    degreeCoeff_eq_zero_of_mem_lattice h hn⟩
  have hm : 0 < (m : ℤ) := by exact_mod_cast NeZero.pos m
  have hi : (i.val : ℤ) < m := by exact_mod_cast i.val_lt
  rw [← degreeCoeff_val_add_mul]
  have hk' := mul_le_mul_of_nonneg_left (show k + 1 ≤ N by omega) hm.le
  rw [mul_add, mul_one] at hk'
  exact h _ (by omega)

/-- At the zero cutoff all coordinates are power series. -/
theorem mem_step_zero_iff (x : V) :
    x ∈ vanishingStep (degreeCoeff R m) 0 ↔ ∀ i, x i ∈ lattice R R 0 := by
  simpa only [mul_zero] using mem_step_mul_iff 0 x

/-- The signed coordinate power translates the full filtration. -/
theorem unitX_smul_mem_step_iff (s k : ℤ) (x : V) :
    (unitX ^ k : R⸨X⸩ˣ) • x ∈ vanishingStep (degreeCoeff R m) (s + m * k) ↔
      x ∈ vanishingStep (degreeCoeff R m) s := by
  refine LinearMap.mem_vanishingStep_shift (degreeCoeff R m) (b := m * k)
    (T := fun y ↦ (unitX ^ k : R⸨X⸩ˣ) • y) ?_ s x
  intro i y
  rw [← degreeCoeff_unitX (i - m * k) k y, sub_add_cancel]

/-- The residue filtration is separated, even with nilpotents in the base. -/
theorem iInf_step_eq_bot (R : Type*) [Semiring R] (m : ℕ) [NeZero m] :
    ⨅ s, vanishingStep (degreeCoeff R m) s = ⊥ := by
  rw [LinearMap.iInf_vanishingStep, Submodule.eq_bot_iff]
  intro x hx
  change x = 0
  apply degreeCoeff_ext
  intro s
  rw [map_zero]
  exact (Submodule.mem_iInf _).mp hx s

/-- Every finite family of Laurent series has a common lower degree bound. -/
theorem iSup_step_eq_top (R : Type*) [Semiring R] (m : ℕ) [NeZero m] :
    ⨆ s, vanishingStep (degreeCoeff R m) s = ⊤ := by
  rw [LinearMap.iSup_vanishingStep_eq_top_iff]
  intro x
  obtain ⟨c, hc⟩ := exists_mem_weightedLattice R (fun i : ZMod m ↦ (i.val : ℚ) / m) x
  have hm : 0 < (m : ℚ) := by exact_mod_cast NeZero.pos m
  have hx : x ∈ vanishingStep (degreeCoeff R m) ⌊c * m⌋ := by
    rw [vanishingStep_degreeCoeff_eq_weightedLattice]
    exact weightedLattice_antitone ((div_le_iff₀ hm).mpr (Int.floor_le _)) hc
  exact ⟨⌊c * m⌋, fun k hk ↦ le_of_not_gt fun h ↦ hk ((LinearMap.mem_vanishingStep _).mp hx k h)⟩

end QPainleve.LaurentSeries
