/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import QPainleve.Data.ZMod.Cyclic.Difference
public import QPainleve.LinearAlgebra.BilinearForm.Cycle.Basic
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
        simpa only [b, sub_add_cancel] using ZMod.sum_sub_prev (n := n)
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

include h hd in
/-- A multidegree is obtained from the boundary precisely when both its
total and its cyclic weighted residue vanish. -/
theorem exists_mem_span_pairing_iff (v : ZMod n → ℤ) :
    (∃ z ∈ span ℤ (Set.range D), ∀ i, B (D i) z = v i) ↔
      (∑ i, v i) = 0 ∧ (∑ i, i * (v i : ZMod n)) = 0 := by
  constructor
  · rintro ⟨z, hz, he⟩
    obtain ⟨a, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).mp hz
    constructor
    · simpa only [← he, h.boundary_pairing hd, sub_add_cancel] using
        ZMod.sum_sub_prev (n := n) (fun i ↦ a (i + 1) - a i)
    · have hq := congrArg (h.degreeMoment hd) ((Submodule.Quotient.mk_eq_zero _).mpr hz)
      simpa only [HasCyclePairings.degreeMoment_mk, he, map_zero] using hq
  · rintro ⟨hs, hw⟩
    obtain ⟨b, hb, hv⟩ := exists_sum_eq_zero_and_sub_sub_one_eq v hs hw
    obtain ⟨a, ha⟩ := exists_forall_vadd_one_eq_add (n := n) hb
    have hdiff (i : ZMod n) : a (i + 1) - a i = b i := by
      rw [add_comm, ← vadd_eq_add, ha, add_sub_cancel_left]
    refine ⟨_, (mem_span_range_iff_exists_fun ℤ).mpr ⟨a, rfl⟩, fun i ↦ ?_⟩
    have he := hdiff (i - 1)
    rw [sub_add_cancel] at he
    rw [h.boundary_pairing hd, hdiff, he, hv]

end LinearMap.BilinForm.HasCyclePairings
