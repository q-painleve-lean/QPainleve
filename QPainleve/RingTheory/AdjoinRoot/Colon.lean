/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Colon
import TauCeti.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination

/-!
# Colons of factored equations in a monogenic algebra

A factorisation modulo a scalar determines a colon ideal. Only the
factor used for division has to be monic. No cancellation of the
scalar is needed.
-/

public noncomputable section

open Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {f g p : R[X]} {a : R}

/-- If `f ≡ g * p` modulo `a` with `g` monic, multiplication by the class of
`g` sends precisely the elements of `(a, p)` into `(a)`. -/
theorem dvd_mul_mk_iff_mem_span_pair (hg : g.Monic) (h : C a ∣ f - g * p)
    (x : AdjoinRoot f) :
    of f a ∣ mk f g * x ↔ x ∈ Ideal.span {of f a, mk f p} := by
  obtain ⟨q, hq⟩ := h
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨r, rfl⟩ := mk_surjective x
    obtain ⟨s, rfl⟩ := mk_surjective y
    have H : mk f (g * r) = mk f (C a * s) := by rw [map_mul, map_mul, mk_C, hy]
    obtain ⟨t, ht⟩ := mk_eq_mk.mp H
    have he : g * (r - t * p) = C a * (s + q * t) := by
      linear_combination ht + t * hq
    have hd : C a ∣ r - t * p := by
      have h := C_dvd_divByMonic_sub_of_dvd_sub_mul (q := 0) (a := r - t * p) (t := a) hg
        (by rw [zero_sub, dvd_neg]; exact ⟨_, he⟩)
      simpa only [zero_divByMonic, zero_sub, dvd_neg] using h
    obtain ⟨u, hd⟩ := hd
    refine Ideal.mem_span_pair.mpr ⟨mk f u, mk f t, ?_⟩
    have hm := congrArg (mk f) hd
    rw [map_sub, map_mul, map_mul, mk_C] at hm
    rw [mul_comm _ (of f a), ← hm, sub_add_cancel]
  · intro hx
    obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp hx
    have hm := congrArg (mk f) hq
    rw [map_sub, mk_self, map_mul, map_mul, mk_C] at hm
    refine ⟨u * mk f g - v * mk f q, ?_⟩
    linear_combination -v * hm

/-- The same factorization computes the colon by the two-generator ideal
of the scalar and the monic factor. -/
theorem colon_span_pair_of_monic (hg : g.Monic) (h : C a ∣ f - g * p) :
    (Ideal.span {of f a}).colon (Ideal.span {of f a, mk f g}) =
      Ideal.span {of f a, mk f p} := by
  rw [Ideal.colon_span]
  ext x
  rw [Submodule.mem_colon, ← dvd_mul_mk_iff_mem_span_pair hg h, Set.forall_mem_insert,
    Set.forall_mem_singleton, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
    smul_eq_mul, smul_eq_mul, mul_comm x (mk f g), and_iff_right (dvd_mul_left _ _)]

end AdjoinRoot
