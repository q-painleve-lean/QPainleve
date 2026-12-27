/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import QPainleve.Algebra.BigOperators.Finset.Equiv
public import QPainleve.LinearAlgebra.BilinearForm.Cycle.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Data.ZMod.Torsor

/-! # The cyclic moment of an integral null cycle -/

public section

open TauCeti Submodule

namespace LinearMap.BilinForm.HasCyclePairings

variable {M : Type*} [AddCommGroup M] [scalar : Module ℤ M] {B : LinearMap.BilinForm ℤ M}
    {n : ℕ} [NeZero n] {D : ZMod n → M}

/-- The weighted sum of the degrees modulo the cycle length is unchanged
by adding an integral combination of components. -/
noncomputable def degreeMoment (h : B.HasCyclePairings D)
    (hd : ∀ i, B (D i) (∑ j, D j) = 0) : (M ⧸ span ℤ (Set.range D)) →ₗ[ℤ] ZMod n :=
  (span ℤ (Set.range D)).liftQ
    (∑ j, j • (Int.castAddHom (ZMod n)).toIntLinearMap.comp (B (D j))) (by
      have hscalar : scalar = (AddCommGroup.uniqueIntModule (M := M)).default :=
        Subsingleton.elim _ _
      subst scalar
      intro z hz
      obtain ⟨a, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).mp hz
      let b (i : ZMod n) := a (i + 1) - a i
      have hb : ∑ i, b i = 0 := by
        simpa [b] using Equiv.sum_sub_comp_eq_zero (Equiv.subRight (1 : ZMod n))
          (fun i ↦ a (i + 1))
      have hv (i : ZMod n) : B (D i) (∑ j, a j • D j) = b i - b (i - 1) := by
        rw [h.boundary_pairing hd]
        simp [b]
      apply LinearMap.mem_ker.mpr
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        AddMonoidHom.coe_toIntLinearMap, Int.coe_castAddHom, smul_eq_mul, hv, Int.cast_sub,
        neg_sub_neg, Finset.sum_neg_distrib, ← Int.cast_sum, hb, Int.cast_zero, neg_zero,
        mul_zero] using sum_mul_sub_shift (fun i ↦ -(b i : ZMod n)) 1)

variable (h : B.HasCyclePairings D) (hd : ∀ i, B (D i) (∑ j, D j) = 0)

/-- Evaluate the moment of a class on any representative. -/
@[simp] theorem degreeMoment_mk (x : M) :
    h.degreeMoment hd (Submodule.Quotient.mk x) = ∑ i, i * (B (D i) x : ZMod n) := by
  simp [degreeMoment]

end LinearMap.BilinForm.HasCyclePairings
