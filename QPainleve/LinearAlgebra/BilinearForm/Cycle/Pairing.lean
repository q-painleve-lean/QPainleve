/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Hom

import Mathlib.Tactic.Ring
public import QPainleve.LinearAlgebra.BilinearForm.Cycle.Basic

/-!
# Pairing on a cycle

When the Gram matrix is the negative cycle Laplacian, pairing with a component
computes the cyclic second difference. Over a ring without additive torsion,
the weights of a combination pairing to zero with every component are constant.
-/

public section

open LinearMap

variable {n : ℕ} [NeZero n]

namespace LinearMap.BilinForm

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {B : LinearMap.BilinForm R V} {D : ZMod n → V}
  (hGram : ∀ i j, B (D i) (D j) =
    (-2 : R) * (if i = j then 1 else 0) +
      (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0))

include hGram in
omit [NeZero n] in
/-- The signed cycle Gram matrix gives the cycle pairings for the flipped form. -/
theorem hasCyclePairings_flip : B.flip.HasCyclePairings D := by
  rw [BilinForm.hasCyclePairings_iff]
  intro i k hik
  rw [BilinForm.flip_apply, hGram k i, ite_eq_right hik.symm, mul_zero, zero_add]
  simp only [eq_sub_iff_add_eq, (eq_comm : i + 1 = k ↔ k = i + 1), add_comm]

include hGram in
/-- Each boundary component pairs to zero with the total class. -/
theorem pairing_sum_of_cycleGram (j : ZMod n) : B (∑ i, D i) (D j) = 0 := by
  apply (hasCyclePairings_flip hGram).gram_eq_neg_cyclicLaplacian_iff.mp _ j
  rw [(hasCyclePairings_flip hGram).gram_eq_diagonal_sub, sub_eq_iff_eq_add,
    neg_add_cancel, Matrix.diagonal_eq_zero]
  funext i
  rw [Pi.zero_apply, BilinForm.flip_apply, hGram, TauCeti.cyclicLaplacian_apply]
  simp only [ite_true, mul_one]
  ring

include hGram in
/-- Pairing a boundary combination with a component takes the second cyclic difference
of the coefficients. -/
theorem pairing_sum_smul (a : ZMod n → R) (j : ZMod n) :
    B (∑ i, a i • D i) (D j) = (a (j + 1) - a j) - (a j - a (j - 1)) :=
  (hasCyclePairings_flip hGram).boundary_pairing (pairing_sum_of_cycleGram hGram) a j

include hGram in
/-- A combination orthogonal to every component of a cycle with Laplacian Gram matrix
has constant coefficients, over any additively torsion-free coefficient ring. -/
theorem coeff_eq_const_of_pairing_eq_zero [IsAddTorsionFree R] (a : ZMod n → R)
    (ha : ∀ j, B (∑ i, a i • D i) (D j) = 0) (i : ZMod n) : a i = a 0 :=
  (hasCyclePairings_flip hGram).coeff_eq_const_of_pairing_eq_zero
    (pairing_sum_of_cycleGram hGram) a ha i

end LinearMap.BilinForm
