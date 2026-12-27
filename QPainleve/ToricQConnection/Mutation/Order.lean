/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Mutation.Factor
public import TauCeti.RingTheory.LaurentSeries.Basic
import QPainleve.RingTheory.HahnSeries.Order

/-! # Local orders of signed mutation products -/

public section

open HahnSeries TauCeti.LaurentSeries
open scoped LaurentSeries

namespace QPainleve.ToricQConnection

variable {R : Type*} [Ring R] [NoZeroDivisors R] {q : Rˣ} {C : R⸨X⸩}
  (h : ∀ i : ℤ, IsUnit (1 - q ^ i • C))

/-- If every orbit factor has the same order, the order of the signed
product is that common order times the signed index. -/
theorem order_mutationFactor_of_const {d : ℤ}
    (hd : ∀ i : ℤ, (1 - q ^ i • C).order = d) (n : ℤ) :
    (mutationFactor h n).val.order = n * d := by
  apply Multiplicative.ofAdd.injective
  rw [← unitOrderHom_apply, mutationFactor_def, Int.map_shiftProduct]
  simp only [unitOrderHom_apply, IsUnit.unit_spec, hd, Int.shiftProduct_const]
  exact (ofAdd_zsmul ..).symm

/-- Away from the orbit, every factor has order zero, so the signed product
has order zero in both directions. -/
theorem order_mutationFactor_eq_zero
    (h₀ : ∀ i : ℤ, (1 - q ^ i • C).order = 0) (n : ℤ) :
    (mutationFactor h n).val.order = 0 := by
  simpa using order_mutationFactor_of_const h h₀ n

/-- Away from order zero the endpoint order is n times the smaller
of the orders of the two terms. In particular it is −n at zero and
zero at infinity for C = p/X. -/
theorem order_mutationFactor_of_ne_zero (hc : C.order ≠ 0) (n : ℤ) :
    (mutationFactor (q := q) (C := C) h n).val.order = n * min 0 C.order := by
  have hn : C ≠ 0 := by rintro rfl; simp at hc
  have := nontrivial_of_ne _ _ (leadingCoeff_ne_zero.mpr hn)
  have he (i : ℤ) : (1 - q ^ i • C).order = min 0 C.order := by
    apply WithTop.coe_injective
    rw [order_eq_orderTop_of_ne_zero (h i).ne_zero, sub_eq_add_neg]
    rcases lt_or_gt_of_ne hc with hl | hl
    · rw [orderTop_add_eq_right, orderTop_neg, orderTop_smul, min_eq_right hl.le,
        order_eq_orderTop_of_ne_zero hn]
      rw [orderTop_neg, orderTop_smul, orderTop_one, ← order_eq_orderTop_of_ne_zero hn]
      exact_mod_cast hl
    · rw [orderTop_add_eq_left, orderTop_one, min_eq_left hl.le, WithTop.coe_zero]
      rw [orderTop_neg, orderTop_smul, orderTop_one]
      exact zero_lt_orderTop_of_order hl
  exact order_mutationFactor_of_const h he n

/-- At a zero of a single orbit factor, the order is its multiplicity
times the signed number of crossings. In particular at qʲp one gets
[0 < j] − [n < j] when the factor has a simple zero. -/
theorem order_mutationFactor_at_orbit (hq : Function.Injective fun i : ℤ ↦ q ^ i)
    {j : ℤ} (hj : 0 < (1 - q ^ j • C).order) (n : ℤ) :
    (mutationFactor h n).val.order =
      ((if 0 < j then 1 else 0 : ℤ) - (if n < j then 1 else 0 : ℤ)) *
        (1 - q ^ j • C).order := by
  have hn : 1 - q ^ j • C ≠ 0 := by rintro he; simp [he] at hj
  have := nontrivial_of_ne _ _ (leadingCoeff_ne_zero.mpr hn)
  have he (i : ℤ) : unitOrderHom R (h i).unit =
      if i = j then Multiplicative.ofAdd (1 - q ^ j • C).order else 1 := by
    rw [unitOrderHom_apply, IsUnit.unit_spec]
    split
    · subst i
      rfl
    rename_i hi
    have hu : (↑(q ^ j) : R) - ↑(q ^ i) ≠ 0 :=
      sub_ne_zero.mpr fun e ↦ hi (hq (Units.ext e.symm))
    have ha : q ^ j • (1 - q ^ i • C) =
        single 0 ((↑(q ^ j) : R) - ↑(q ^ i)) + q ^ i • (1 - q ^ j • C) := by
      rw [smul_sub, smul_sub, ← mul_smul, (Commute.zpow_zpow_self q j i).eq,
        mul_smul, ← add_sub_assoc,
        ← sub_add_cancel ((q ^ j) • (1 : R⸨X⸩)) ((q ^ i) • (1 : R⸨X⸩)),
        Units.smul_def (q ^ j) (1 : R⸨X⸩), Units.smul_def (q ^ i) (1 : R⸨X⸩), ← sub_smul,
        ← single_zero_mul_eq_smul, mul_one]
    suffices (1 - q ^ i • C).order = 0 by rw [this]; rfl
    apply WithTop.coe_injective
    rw [order_eq_orderTop_of_ne_zero (h i).ne_zero, ← orderTop_smul (q ^ j), ha,
      orderTop_add_eq_left, orderTop_single hu]
    rw [orderTop_single hu, orderTop_smul, WithTop.coe_zero]
    exact zero_lt_orderTop_of_order hj
  apply Multiplicative.ofAdd.injective
  rw [← unitOrderHom_apply, mutationFactor_def, Int.map_shiftProduct]
  simp only [he, Int.shiftProduct_single]
  exact (ofAdd_zsmul ..).symm

end QPainleve.ToricQConnection
