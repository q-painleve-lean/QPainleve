/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Cons
public import TauCeti.LinearAlgebra.Determinant.Prod
public import Mathlib.Basic.ExistsUnique
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Fibres of a unimodular linear form in two variables -/

public section

namespace MonomialFiber

variable {R : Type*} [CommRing R] {m a u v : R} (hb : m * u + a * v = 1)

include hb

/-- Cramer's identity recovers the original exponents from the degree
and displacement for a unimodular pair. -/
theorem recover_exponents (i j : R) :
    u * (m * i + a * j) + -a * (u * j - v * i) = i ∧
    v * (m * i + a * j) + m * (u * j - v * i) = j := by
  have H := Module.Basis.det_vecCons_fin_two_smul_eq_sub
    (Module.Basis.finTwoProd R) (u, v) (-a, m) (i, j)
  simp only [Module.Basis.det_finTwoProd_apply, mul_neg, sub_neg_eq_add, mul_comm u m,
    mul_comm v a, hb, one_smul, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at H
  constructor
  · linear_combination -H.1
  · linear_combination -H.2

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
