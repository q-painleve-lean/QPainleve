/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Int.Defs
import TauCeti.Algebra.Group.Basic

/-! # Ordered products of integer-indexed sequences -/

public section

namespace Int

variable {G H : Type*} [Group G] [Group H]

/-- Ordered product with right increments. A positive index includes
factors 1 through n, while a negative index starts by inverting factor 0. -/
def shiftProduct (a : ℤ → G) (n : ℤ) : G :=
  n.inductionOn' (motive := fun _ ↦ G) 0 1 (fun k _ x ↦ x * a (k + 1))
    (fun k _ x ↦ x * (a k)⁻¹)

/-- Unfold the ordered product at an arbitrary integer index. -/
theorem shiftProduct_def (a : ℤ → G) (n : ℤ) :
    shiftProduct a n = n.inductionOn' (motive := fun _ ↦ G) 0 1
      (fun k _ x ↦ x * a (k + 1)) (fun k _ x ↦ x * (a k)⁻¹) := by rfl

@[simp] theorem shiftProduct_zero (a : ℤ → G) : shiftProduct a 0 = 1 := by
  rw [shiftProduct, inductionOn'_self]

theorem shiftProduct_add_one (a : ℤ → G) (n : ℤ) :
    shiftProduct a (n + 1) = shiftProduct a n * a (n + 1) := by
  by_cases hn : 0 ≤ n
  · rw [shiftProduct, inductionOn'_add_one hn]
    rfl
  · have h : shiftProduct a ((n + 1) - 1) = shiftProduct a (n + 1) * (a (n + 1))⁻¹ := by
      rw [shiftProduct, inductionOn'_sub_one (by omega : n + 1 ≤ 0)]
      rfl
    simp only [add_sub_cancel_right] at h
    rw [h, inv_mul_cancel_right]

theorem shiftProduct_sub_one (a : ℤ → G) (n : ℤ) :
    shiftProduct a (n - 1) = shiftProduct a n * (a n)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  simpa using (shiftProduct_add_one a (n - 1)).symm

@[simp] theorem shiftProduct_one (a : ℤ → G) : shiftProduct a 1 = a 1 := by
  simpa using shiftProduct_add_one a 0

@[simp] theorem shiftProduct_neg_one (a : ℤ → G) : shiftProduct a (-1) = (a 0)⁻¹ := by
  simpa using shiftProduct_sub_one a 0

/-- Product over consecutive signed intervals, with the second interval
computed in the translated sequence. -/
theorem shiftProduct_add (a : ℤ → G) (u v : ℤ) :
    shiftProduct a (u + v) = shiftProduct a u * shiftProduct (fun n ↦ a (u + n)) v := by
  induction v using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ k _ ih =>
    rw [← add_assoc, shiftProduct_add_one, ih, shiftProduct_add_one, mul_assoc, add_assoc]
  | pred k _ ih =>
    rw [← add_sub_assoc, shiftProduct_sub_one, ih, shiftProduct_sub_one, mul_assoc]

@[simp] theorem map_shiftProduct {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    (f : F) (a : ℤ → G) (n : ℤ) :
    f (shiftProduct a n) = shiftProduct (fun k ↦ f (a k)) n := by
  induction n using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ k _ ih => rw [shiftProduct_add_one, map_mul, ih, shiftProduct_add_one]
  | pred k _ ih => rw [shiftProduct_sub_one, map_mul, map_inv, ih, shiftProduct_sub_one]

/-- A multiplicative discrete derivative telescopes for either sign of n. -/
theorem shiftProduct_eq_of_mul (a b : ℤ → G) (h : ∀ i, b i * a (i + 1) = b (i + 1))
    (n : ℤ) : shiftProduct a n = (b 0)⁻¹ * b n := by
  induction n using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ k _ ih => rw [shiftProduct_add_one, ih, mul_assoc, h]
  | pred k _ ih =>
    have hk : b (k - 1) * a k = b k := by simpa using h (k - 1)
    rw [shiftProduct_sub_one, ih, mul_assoc, ← eq_mul_inv_iff_mul_eq.mpr hk]

@[simp] theorem shiftProduct_const (b : G) (n : ℤ) :
    shiftProduct (fun _ ↦ b) n = b ^ n := by
  simpa using shiftProduct_eq_of_mul (fun _ ↦ b) (fun i ↦ b ^ i)
    (fun i ↦ (zpow_add_one b i).symm) n

/-- A factor at position j contributes once in the positive direction
and with opposite sign if the interval is traversed backwards. -/
theorem shiftProduct_single (j : ℤ) (b : G) (n : ℤ) :
    shiftProduct (fun i ↦ if i = j then b else 1) n =
      b ^ ((if 0 < j then 1 else 0 : ℤ) - (if n < j then 1 else 0 : ℤ)) := by
  let c (i : ℤ) := b ^ (-(if i < j then 1 else 0 : ℤ))
  have h (i : ℤ) : c i * (if i + 1 = j then b else 1) = c (i + 1) := by
    unfold c
    split_ifs <;> first | omega | simp
  rw [shiftProduct_eq_of_mul _ c h]
  simp [c, zpow_sub]

/-- If conjugation advances the sequence by one, the ordered product
measures the change in signed powers after twisting the generator. -/
theorem shiftProduct_of_conj {a : ℤ → G} {h : G}
    (ha : ∀ i, h * a i * h⁻¹ = a (i + 1)) (n : ℤ) :
    shiftProduct a n = (h * a 0) ^ n * (h ^ n)⁻¹ := by
  let b (i : ℤ) := (h * a 0) ^ i * (h ^ i)⁻¹
  have hb (i : ℤ) : b i * a (i + 1) = b (i + 1) := by
    have hc := TauCeti.zpow_conj_of_conj ha (i + 1) 0
    rw [zero_add] at hc
    unfold b
    rw [← hc, zpow_add_one, zpow_add_one]
    simp only [mul_assoc, inv_mul_cancel_left]
  rw [shiftProduct_eq_of_mul a b hb]
  simp [b]

end Int
