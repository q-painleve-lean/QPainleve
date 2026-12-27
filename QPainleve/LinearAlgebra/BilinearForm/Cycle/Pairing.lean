/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Hom

import QPainleve.Data.ZMod.Cyclic.Difference
import Mathlib.Tactic.Ring
import QPainleve.LinearAlgebra.BilinearForm.Cycle.Basic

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
  have h : B.flip.HasCyclePairings D := by
    rw [BilinForm.hasCyclePairings_iff]
    intro i k hik
    rw [BilinForm.flip_apply, hGram k i, ite_eq_right hik.symm, mul_zero, zero_add]
    simp only [eq_sub_iff_add_eq, (eq_comm : i + 1 = k ↔ k = i + 1), add_comm]
  have hdiag : B (D j) (D j) + TauCeti.cyclicLaplacian n R j j = 0 := by
    rw [hGram, TauCeti.cyclicLaplacian_apply]
    simp only [ite_true, mul_one]
    ring
  rw [← BilinForm.flip_apply B, h.pairing_sum_smul, BilinForm.flip_apply, hdiag]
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
