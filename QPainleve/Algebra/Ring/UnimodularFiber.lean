/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.ExistsUnique
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Fibres of a unimodular linear form in two variables -/

public section

namespace MonomialFiber

variable {R : Type*} [CommRing R] {m a u v : R} (hb : m * u + a * v = 1)

include hb

/-- The degree and the complementary exponent recover both original exponents. -/
theorem recover_exponents (i j : R) :
    u * (m * i + a * j) + -a * (u * j - v * i) = i ∧
    v * (m * i + a * j) + m * (u * j - v * i) = j := by
  constructor
  · linear_combination i * hb
  · linear_combination j * hb

/-- The full fibre of a unimodular linear form, with unique displacement. -/
theorem degree_eq_iff {i j k l : R} :
    m * i + a * j = m * k + a * l ↔
      ∃! t : R, k = i - a * t ∧ l = j + m * t := by
  constructor
  · intro h
    obtain ⟨hi, hj⟩ := recover_exponents hb i j
    obtain ⟨hk, hl⟩ := recover_exponents hb k l
    rw [h] at hi hj
    refine ⟨(u * l - v * k) - (u * j - v * i), ⟨?_, ?_⟩, ?_⟩
    · linear_combination hi - hk
    · linear_combination hj - hl
    · rintro t ⟨rfl, rfl⟩
      linear_combination -t * hb
  · rintro ⟨t, ⟨rfl, rfl⟩, _⟩
    ring

end MonomialFiber
