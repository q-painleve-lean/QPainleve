/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.AddConstMap.Basic
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Data.Int.Interval

/-! # Representatives of inversion orbits on the integer line -/

public section

open Set

/-- A simultaneous translation putting the first index in the
fundamental interval gives the unique normalized representative. -/
theorem Int.normalized_pair_iff {m x y : ℤ} {s t : ℤ} (hs : s ∈ Ico 0 m) :
    (∃ d, m ∣ d ∧ s = x + d ∧ t = y + d) ↔
      (s, t) = (x % m, y + (x % m - x)) := by
  constructor
  · rintro ⟨d, hd, he, ht⟩
    have hg : x ≡ s [ZMOD m] := Int.modEq_iff_dvd.mpr (by rw [he, add_sub_cancel_left]; exact hd)
    rw [hg.eq, Int.emod_eq_of_lt hs.1 hs.2, Prod.mk.injEq]
    exact ⟨rfl, by omega⟩
  · rintro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨x % m - x, Int.modEq_iff_dvd.mp (by simp [Int.ModEq]), by omega, rfl⟩

/-- A map commuting with one integer translation commutes with every
translation by a multiple of that period. -/
theorem AddConstMapClass.map_add_of_dvd {m d : ℤ} {F : Type*} [FunLike F ℤ ℤ]
    [AddConstMapClass F ℤ ℤ m m] (g : F) (z : ℤ) (hd : m ∣ d) : g (z + d) = g z + d := by
  obtain ⟨k, rfl⟩ := hd
  simpa only [mul_comm m k, zsmul_eq_mul, Int.cast_id] using AddConstMapClass.map_add_zsmul g z k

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
theorem finite_periodicInversions (hf : Periodic (fun i ↦ f i - i) m) :
    (periodicInversions m f).Finite := by
  rcases le_or_gt m 0 with hm | hm
  · apply Set.finite_empty.subset
    rintro ⟨x, y⟩ h
    obtain ⟨⟨hx, hx'⟩, -⟩ := mem_periodicInversions.mp h
    omega
  apply finite_periodicInversions_of_bddBelow
  refine (((finite_Ico 0 m).image (fun i ↦ f i - i)).bddBelow).mono ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy, he⟩ := hf.exists_mem_Ico₀ hm x
  exact ⟨y, hy, he.symm⟩

/-- Normalize any pair by putting the first input in one period.
Simultaneous translation preserves the inversion test. -/
theorem mem_periodicInversions_emod_iff {F : Type*} [FunLike F ℤ ℤ]
    [AddConstMapClass F ℤ ℤ m m] (hm : 0 < m) (g : F) (x y : ℤ) :
    (x % m, y + (x % m - x)) ∈ periodicInversions m g ↔ x < y ∧ g y < g x := by
  have hd : m ∣ x % m - x := Int.modEq_iff_dvd.mp (by simp [Int.ModEq])
  have he (z : ℤ) := AddConstMapClass.map_add_of_dvd g z hd
  have hx := he x
  rw [add_sub_cancel] at hx
  rw [mem_periodicInversions, hx, he y, and_iff_right
    (show x % m ∈ Ico 0 m from ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩)]
  omega

/-- A monotone map has no inversion in any fundamental interval. -/
@[simp] theorem periodicInversions_eq_empty_of_monotone (hf : Monotone f) :
    periodicInversions m f = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun ⟨_, _⟩ h ↦
    (mem_periodicInversions.mp h).2.2.not_ge (hf (mem_periodicInversions.mp h).2.1.le)

/-- For periodic displacement, the absence of inversion representatives
detects monotonicity on the entire integer line. -/
theorem periodicInversions_eq_empty_iff (hm : 0 < m) (hf : Periodic (fun i ↦ f i - i) m) :
    periodicInversions m f = ∅ ↔ Monotone f := by
  refine ⟨fun h x y hxy ↦ le_of_not_gt fun h' ↦ ?_, periodicInversions_eq_empty_of_monotone⟩
  let g : AddConstMap ℤ ℤ m m := ⟨f, fun i ↦ by have := hf i; dsimp at this; omega⟩
  have hi := (mem_periodicInversions_emod_iff hm g x y).mpr
    ⟨lt_of_le_of_ne hxy (ne_of_apply_ne f h'.ne.symm), h'⟩
  exact Set.eq_empty_iff_forall_notMem.mp h _ hi

end Function
