/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.AddConstMap.Equiv
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Int.Interval

/-! # Congruences and translations on the integer line -/

public section

open scoped AddConstMap
open Finset

/-- For a period greater than one, two consecutive integers cannot
represent the same residue. -/
theorem Int.ModEq.not_add_one {x a m : ℤ} (hm : 1 < m) (h : x ≡ a [ZMOD m]) :
    ¬ x + 1 ≡ a [ZMOD m] := by
  intro he
  have hd : m ∣ 1 := Int.add_modEq_left_iff.mp (he.trans h.symm)
  exact (not_le.mpr hm) (Int.le_of_dvd zero_lt_one hd)

/-- A map commuting with one integer translation commutes with every
translation by a multiple of that period. -/
theorem AddConstMapClass.map_add_of_dvd {m d : ℤ} {F : Type*} [FunLike F ℤ ℤ]
    [AddConstMapClass F ℤ ℤ m m] (g : F) (z : ℤ) (hd : m ∣ d) : g (z + d) = g z + d := by
  obtain ⟨k, rfl⟩ := hd
  simpa only [mul_comm m k, zsmul_eq_mul, Int.cast_id] using AddConstMapClass.map_add_zsmul g z k

/-- A map commuting with translation by the period respects congruence
modulo that period. -/
theorem AddConstMapClass.map_modEq {m a b : ℤ} {F : Type*} [FunLike F ℤ ℤ]
    [AddConstMapClass F ℤ ℤ m m] (g : F) (h : a ≡ b [ZMOD m]) :
    g a ≡ g b [ZMOD m] := by
  have ht := AddConstMapClass.map_add_of_dvd g a h.dvd
  rw [add_sub_cancel] at ht
  rw [ht]
  exact Int.modEq_iff_dvd.mpr (by rw [add_sub_cancel_left]; exact h.dvd)

/-- Equivariance for translation by the period also transports congruences. -/
theorem AddConstEquiv.modEq_apply_iff {m : ℤ} (p : ℤ ≃+c[m, m] ℤ) (x y : ℤ) :
    p x ≡ y [ZMOD m] ↔ x ≡ p.symm y [ZMOD m] := by
  constructor
  · intro h
    simpa using AddConstMapClass.map_modEq p.symm h
  · intro h
    simpa using AddConstMapClass.map_modEq p h

/-- A translation-equivariant bijection visits each residue class exactly
once in a period. The sum picks out the contribution at that residue. -/
theorem AddConstEquiv.sum_ite_modEq {m : ℤ} (hm : 0 < m) (p : ℤ ≃+c[m, m] ℤ) (a : ℤ)
    {M : Type*} [AddCommMonoid M] (b : M) :
    ∑ i ∈ Ico 0 m, (if p i ≡ a [ZMOD m] then b else 0) = b := by
  have he : p.symm a % m ∈ Ico 0 m :=
    mem_Ico.mpr ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩
  trans ∑ i ∈ Ico 0 m, if i = p.symm a % m then b else 0
  swap
  · simp [he]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_Ico.mp hi
  simp only [AddConstEquiv.modEq_apply_iff p]
  simp only [Int.ModEq, Int.emod_eq_of_lt hi'.1 hi'.2]
