/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Set.Card

/-!
# Invariant subspaces for separated coordinate actions

Normalize at one nonzero entry and subtract the matching scalar multiple.
The remaining vector has smaller support and retains every other nonzero entry.
-/

public section

namespace Submodule

variable {K ι : Type*} [DivisionRing K] [DecidableEq ι] {W : Submodule K (ι → K)}
  {T : ι → K → K}

/-- Separate any coordinate of a finitely supported vector in an invariant
subspace. The diagonal action need not be additive. -/
theorem single_mem_of_separated_action
    (hT : ∀ x ∈ W, (fun i ↦ T i (x i)) ∈ W)
    (hz : ∀ i, T i 0 = 0)
    (hs : ∀ i j, i ≠ j → ∀ t, T i t = T j 1 * t → t = 0)
    {x : ι → K} (hx : x ∈ W) (hf : (Function.support x).Finite)
    {i : ι} (hi : x i ≠ 0) : Pi.single i (1 : K) ∈ W := by
  classical
  by_cases ho : ∃ j, j ≠ i ∧ x j ≠ 0
  · obtain ⟨j, hji, hj⟩ := ho
    let y := (x j)⁻¹ • x
    have hy : y ∈ W := W.smul_mem _ hx
    let z := (fun k ↦ T k (y k)) - T j 1 • y
    have hw : z ∈ W := W.sub_mem (hT y hy) (W.smul_mem _ hy)
    have hsub : Function.support z ⊂ Function.support x := by
      constructor
      · intro k hk he
        exact hk (by simp [z, y, he, hz])
      · intro h
        exact h hj (by simp [z, y, hj])
    have hzi : z i ≠ 0 := by
      intro he
      have hyi := hs i j (Ne.symm hji) (y i) (sub_eq_zero.mp he)
      exact (mul_ne_zero (inv_ne_zero hj) hi) hyi
    exact single_mem_of_separated_action hT hz hs hw (hf.subset hsub.subset) hzi
  · have he : (x i)⁻¹ • x = Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [hi]
      · simp [hj, show x j = 0 from by_contra fun h ↦ ho ⟨j, hj, h⟩]
    exact he ▸ W.smul_mem (x i)⁻¹ hx
termination_by (Function.support x).ncard
decreasing_by exact Set.ncard_lt_ncard hsub hf

end Submodule
