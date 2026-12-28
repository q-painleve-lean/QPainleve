/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient

/-! # Finite intervals of a decreasing filtration with constant grade dimension -/

public section

namespace Submodule

open Module

universe u

variable {R : Type*} [Ring R] {M : Type u} [AddCommGroup M] [Module R M] {F : ℤ → Submodule R M}
    (ha : Antitone F) (hf : ∀ i, Module.Finite R ((F i).Subquotient (F (i + 1))))

include ha hf in
/-- Finite grades give finite intervals, even when the ambient module is infinite. -/
theorem finite_filtrationInterval {l r : ℤ} (h : l ≤ r) :
    Module.Finite R ((F l).Subquotient (F r)) := by
  induction r using Int.inductionOn' (b := l) with
  | pred r hr => omega
  | zero =>
    have : Subsingleton ((F l).Subquotient (F l)) :=
      Quotient.subsingleton_iff.mpr (comap_subtype_self _)
    infer_instance
  | succ r hr ih =>
    have := ih hr
    have := hf r
    exact finite_subquotient_trans (ha hr) (ha (show r ≤ r + 1 by omega))

include ha hf in
/-- For constant grade dimension, the dimension of an interval is its
length times the common dimension. -/
theorem finrank_filtrationInterval [StrongRankCondition R] [HasRankNullity.{u} R]
    (d : ℕ) (hd : ∀ i, finrank R ((F i).Subquotient (F (i + 1))) = d)
    {l r : ℤ} (h : l ≤ r) :
    (finrank R ((F l).Subquotient (F r)) : ℤ) = (r - l) * d := by
  induction r using Int.inductionOn' (b := l) with
  | pred r hr => omega
  | zero =>
    have : Subsingleton ((F l).Subquotient (F l)) :=
      Quotient.subsingleton_iff.mpr (comap_subtype_self _)
    rw [finrank_eq_zero_of_subsingleton, Nat.cast_zero, sub_self, zero_mul]
  | succ r hr ih =>
    have := finite_filtrationInterval ha hf (show l ≤ r + 1 by omega)
    obtain ⟨he, hi, hs⟩ := Subquotient.shortExact_restrictScalars R (ha hr)
      (ha (show r ≤ r + 1 by omega))
    rw [he.finrank_eq_add hi hs, Nat.cast_add, hd r, ih hr]
    rw [add_sub_right_comm, add_mul, one_mul, add_comm]

end Submodule
