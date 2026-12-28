/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Data.Int.Interval

/-! # Representatives of inversion orbits on the integer line -/

public section

open Set

namespace Function

variable {m : ℤ} {f : ℤ → ℤ}

/-- Representatives of inversions up to simultaneous translation by a
period. Only the first index lies in the chosen fundamental interval. -/
def periodicInversions (m : ℤ) (f : ℤ → ℤ) : Set (ℤ × ℤ) :=
  {z | z.1 ∈ Ico 0 m ∧ z.1 < z.2 ∧ f z.2 < f z.1}

@[simp] theorem mem_periodicInversions {x y : ℤ} :
    (x, y) ∈ periodicInversions m f ↔ x ∈ Ico 0 m ∧ x < y ∧ f y < f x := by rfl

/-- A lower bound on displacement suffices to make the possible second
indices finite for every first index in the fundamental interval. -/
theorem finite_periodicInversions_of_bddBelow
    (h : BddBelow (range fun i ↦ f i - i)) : (periodicInversions m f).Finite := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨u, hu⟩ := ((finite_Ico 0 m).image f).bddAbove
  refine ((finite_Ico 0 m).prod (finite_Ico 0 (u - b))).subset ?_
  rintro ⟨x, y⟩ hz
  obtain ⟨hx, hxy, hy⟩ := mem_periodicInversions.mp hz
  have ht := hu (mem_image_of_mem f hx)
  have hl : b ≤ f y - y := hb ⟨y, rfl⟩
  exact ⟨hx, le_trans hx.1 hxy.le, by omega⟩

/-- A function on the integers with periodic displacement has only
finitely many inversion orbits. -/
theorem finite_periodicInversions (hm : 0 < m) (hf : Periodic (fun i ↦ f i - i) m) :
    (periodicInversions m f).Finite := by
  apply finite_periodicInversions_of_bddBelow
  refine (((finite_Ico 0 m).image (fun i ↦ f i - i)).bddBelow).mono ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy, he⟩ := hf.exists_mem_Ico₀ hm x
  exact ⟨y, hy, he.symm⟩

/-- Periodic displacement is the condition of commuting with the
translation by one period. -/
theorem periodic_displacement_iff :
    Periodic (fun i ↦ f i - i) m ↔ ∀ i, f (i + m) = f i + m := by
  unfold Periodic
  exact forall_congr' fun i ↦ by dsimp only; omega

/-- All translations by multiples of the period commute with the map. -/
theorem Periodic.map_add_of_dvd (hf : Periodic (fun i ↦ f i - i) m)
    {d : ℤ} (hd : m ∣ d) (x : ℤ) : f (x + d) = f x + d := by
  obtain ⟨k, rfl⟩ := hd
  rw [mul_comm]
  exact periodic_displacement_iff.mp (hf.int_mul k) x

/-- Normalize any pair by putting the first input in one period.
Simultaneous translation preserves the inversion test. -/
theorem mem_periodicInversions_emod_iff (hm : 0 < m)
    (hf : Periodic (fun i ↦ f i - i) m) (x y : ℤ) :
    (x % m, y + (x % m - x)) ∈ periodicInversions m f ↔ x < y ∧ f y < f x := by
  have hd : m ∣ x % m - x := Int.modEq_iff_dvd.mp (by simp [Int.ModEq])
  have he := hf.map_add_of_dvd hd x
  rw [add_sub_cancel] at he
  rw [mem_periodicInversions, he, hf.map_add_of_dvd hd y, and_iff_right
    (show x % m ∈ Ico 0 m from ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩)]
  omega

end Function
