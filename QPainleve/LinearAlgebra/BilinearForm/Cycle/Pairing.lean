/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Hom

import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Ring

/-!
# Pairing on a cycle

When the Gram matrix is the negative cycle Laplacian, pairing with a component
computes the cyclic second difference. Over a ring without additive torsion,
the weights of a combination pairing to zero with every component are constant.
-/

public section

open LinearMap

variable {n : ℕ} [NeZero n]

namespace ZMod

/-- A function on a cyclic group invariant under a one-step shift is constant. -/
theorem eq_zero_index_of_add_one {A : Type*} (a : ZMod n → A)
    (ha : ∀ i, a (i + 1) = a i) (i : ZMod n) : a i = a 0 := by
  have h : Function.Periodic a 1 := ha
  simpa only [mul_one, ZMod.natCast_zmod_val] using h.nat_mul_eq i.val

/-- First differences along a cycle sum to zero. -/
theorem sum_sub_prev {A : Type*} [AddCommGroup A] (a : ZMod n → A) :
    ∑ i, (a i - a (i - 1)) = 0 := by
  have h : ∑ i : ZMod n, a (i - 1) = ∑ i, a i :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod n)) a
  rw [Finset.sum_sub_distrib, h, sub_self]

end ZMod

namespace LinearMap.BilinForm

open ZMod (eq_zero_index_of_add_one sum_sub_prev)

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {B : LinearMap.BilinForm R V} {D : ZMod n → V}
  (hGram : ∀ i j, B (D i) (D j) =
    (-2 : R) * (if i = j then 1 else 0) +
      (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0))

include hGram in
/-- Pairing a boundary combination with a component takes the second cyclic difference
of the coefficients. -/
theorem pairing_sum_smul (a : ZMod n → R) (j : ZMod n) :
    B (∑ i, a i • D i) (D j) = (a (j + 1) - a j) - (a j - a (j - 1)) := by
  classical
  simp only [BilinForm.sum_left, BilinForm.smul_left, hGram, mul_add,
    Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  have hplus (i : ZMod n) : j = i + 1 ↔ i = j - 1 := by
    rw [eq_comm, eq_sub_iff_add_eq]
  have hminus (i : ZMod n) : j = i - 1 ↔ i = j + 1 := by
    exact ⟨fun h ↦ sub_eq_iff_eq_add.mp h.symm, fun h ↦ (sub_eq_iff_eq_add.mpr h).symm⟩
  simp only [hplus, hminus, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

include hGram in
/-- A combination orthogonal to every component of a cycle with Laplacian Gram matrix
has constant coefficients, over any additively torsion-free coefficient ring. -/
theorem coeff_eq_const_of_pairing_eq_zero [IsAddTorsionFree R] (a : ZMod n → R)
    (ha : ∀ j, B (∑ i, a i • D i) (D j) = 0) (i : ZMod n) : a i = a 0 := by
  let d (j : ZMod n) := a j - a (j - 1)
  have hd (j : ZMod n) : d (j + 1) = d j := by
    have hj := ha j
    rw [pairing_sum_smul hGram] at hj
    simpa only [d, add_sub_cancel_right, sub_eq_zero] using hj
  have hconst := eq_zero_index_of_add_one d hd
  have hzero : d 0 = 0 := by
    have hsum : ∑ j, d j = 0 := sum_sub_prev a
    simp only [hconst, Finset.sum_const, Finset.card_univ, ZMod.card] at hsum
    exact eq_of_nsmul_eq_nsmul_of_addCommute (NeZero.ne n) (AddCommute.all _ _)
      (hsum.trans (nsmul_zero n).symm)
  apply eq_zero_index_of_add_one a _ i
  intro j
  simpa [d, sub_eq_zero] using (hconst (j + 1)).trans hzero

end LinearMap.BilinForm
