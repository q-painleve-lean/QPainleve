/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-! # Translating integer cuts by signed weights -/

public section

namespace QPainleve

variable {ι : Type*} (b c : ι → ℤ) (r s : ℤ)

/-- Change of cut for the divisor `r[0] + s[∞]` with signed ray weights `b`. -/
def transverseTwistCut (i : ι) : ℤ :=
  c i + (if 0 < b i then -r else s) * b i

theorem transverseTwistCut_apply (i : ι) :
    transverseTwistCut b c r s i = c i + (if 0 < b i then -r else s) * b i := by rfl

@[simp] theorem transverseTwistCut_of_pos {i : ι} (h : 0 < b i) :
    transverseTwistCut b c r s i = c i + -r * b i := by
  simp [transverseTwistCut_apply, h]

@[simp] theorem transverseTwistCut_of_nonpos {i : ι} (h : b i ≤ 0) :
    transverseTwistCut b c r s i = c i + s * b i := by
  simp [transverseTwistCut_apply, h.not_gt]

@[simp] theorem transverseTwistCut_zero_zero :
    transverseTwistCut b c 0 0 = c := by
  ext i
  simp [transverseTwistCut_apply]

@[simp] theorem transverseTwistCut_add (p q : ℤ) :
    transverseTwistCut b (transverseTwistCut b c r s) p q =
      transverseTwistCut b c (r + p) (s + q) := by
  ext i
  simp only [transverseTwistCut_apply]
  split <;> ring

/-- An equal twist at the two ends moves every bound by the absolute weight. -/
theorem transverseTwistCut_self :
    transverseTwistCut b c r r = fun i ↦ c i - r * |b i| := by
  funext i
  rcases lt_or_ge 0 (b i) with h | h
  · rw [transverseTwistCut_of_pos _ _ _ _ h, abs_of_pos h, neg_mul, sub_eq_add_neg]
  · rw [transverseTwistCut_of_nonpos _ _ _ _ h, abs_of_nonpos h, mul_neg, sub_neg_eq_add]

/-- For fixed orders at the two ends, twisting preserves the order of the
original cuts. -/
theorem monotone_transverseTwistCut :
    Monotone fun l ↦ transverseTwistCut b l r s :=
  fun _ _ h i ↦ add_le_add_left (h i) _

end QPainleve
