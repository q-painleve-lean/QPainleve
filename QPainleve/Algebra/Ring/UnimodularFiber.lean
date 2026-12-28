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

/-- The full fibre of a unimodular linear form, with unique displacement. -/
theorem degree_eq_iff {i j k l : R} :
    m * i + a * j = m * k + a * l ↔
      ∃! t : R, k = i - a * t ∧ l = j + m * t := by
  constructor
  · intro h
    have H (x y : R) := Module.Basis.det_vecCons_fin_two_smul_eq_sub
      (Module.Basis.finTwoProd R) (u, v) (-a, m) (x, y)
    simp only [Module.Basis.det_finTwoProd_apply, mul_neg, sub_neg_eq_add, mul_comm u m,
      mul_comm v a, hb, one_smul, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at H
    obtain ⟨hi, hj⟩ := H i j
    obtain ⟨hk, hl⟩ := H k l
    rw [mul_comm i m, mul_comm j a, h, mul_comm m k, mul_comm a l] at hi hj
    refine ⟨(u * l - v * k) - (u * j - v * i), ⟨?_, ?_⟩, ?_⟩
    · linear_combination hk - hi
    · linear_combination hl - hj
    · rintro t ⟨rfl, rfl⟩
      linear_combination -t * hb
  · rintro ⟨t, ⟨rfl, rfl⟩, _⟩
    ring

end MonomialFiber
