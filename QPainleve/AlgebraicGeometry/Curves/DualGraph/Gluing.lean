/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Gluing

/-!
# Gluing constants around an oriented cycle

A trivialization on each component of the normalization of a nodal curve
represents the gluing at each node by a scalar. Changing the component
trivializations multiplies these scalars by the ratios of the vertex scalars
at the two branches of each edge. For an oriented cycle, their product
classifies the gluing constants up to such a change. Once the change at one
vertex is fixed to be one, the remaining changes are uniquely determined.

The edge labels preserve loops and parallel edges, so the same product
applies to cycles with one or two components. Reversing the orientation
inverts the product. This is the scalar calculation in
[Gross, Hacking and Keel, *Moduli of surfaces with an anti-canonical cycle*,
Lemma 2.1](https://arxiv.org/pdf/1211.6367#page=6).
-/

public section

namespace TauCeti.DualGraph

variable {A : Type*} [CommGroup A] {n : ℕ} [NeZero n]

/-- Gluing constants with product one have a unique vertex rescaling
whose scalar at vertex zero is one. -/
theorem existsUnique_reverseMulCoboundary_cycle (b : ZMod n → A)
    (hb : ∏ i : ZMod n, b i = 1) :
    ∃! c : ZMod n → A, c 0 = 1 ∧ (cycle n).reverseMulCoboundary c = b := by
  obtain ⟨z, hz⟩ := (mem_range_reverseMulCoboundary_cycle_iff b).mpr hb
  have step (c : ZMod n → A) (hc : (cycle n).reverseMulCoboundary c = b) (i : ZMod n) :
      c (i + 1) = b i * c i := by
    rw [← hc, reverseMulCoboundary_cycle_apply, div_mul_cancel]
  let c (i : ZMod n) := z i / z 0
  have hc : (cycle n).reverseMulCoboundary c = b := by
    funext i
    rw [reverseMulCoboundary_cycle_apply]
    simp only [c, step z hz]
    rw [mul_div_assoc, mul_div_cancel_right]
  have h0 : c 0 = 1 := div_self' _
  refine ⟨c, ⟨h0, hc⟩, ?_⟩
  rintro d ⟨hd₀, hd⟩
  have h (j : ℕ) : d (j : ZMod n) = c j := by
    induction j with
    | zero => simpa only [Nat.cast_zero, h0] using hd₀
    | succ j ih => rw [Nat.cast_succ, step d hd, step c hc, ih]
  funext i
  simpa only [ZMod.natCast_zmod_val] using h i.val

/-- Two assignments of gluing scalars have the same product precisely when a
unique rescaling normalized at vertex zero takes the first assignment to the second. -/
theorem prod_eq_prod_iff_exists_unique_rescaling (a b : ZMod n → A) :
    (∏ i, a i) = (∏ i, b i) ↔
      ∃! c : ZMod n → A, c 0 = 1 ∧ ∀ i, b i = a i * (c (i + 1) / c i) := by
  have hrel (c : ZMod n → A) :
      (c 0 = 1 ∧ (cycle n).reverseMulCoboundary c = b / a) ↔
        (c 0 = 1 ∧ ∀ i, b i = a i * (c (i + 1) / c i)) := by
    refine and_congr_right fun _ ↦ funext_iff.trans (forall_congr' fun i ↦ ?_)
    rw [reverseMulCoboundary_cycle_apply, Pi.div_apply, eq_div_iff_mul_eq', mul_comm, eq_comm]
  rw [← existsUnique_congr hrel]
  constructor
  · intro h
    apply existsUnique_reverseMulCoboundary_cycle
    simp only [Pi.div_apply, Finset.prod_div_distrib, ← h, div_self']
  · rintro ⟨c, ⟨-, hc⟩, -⟩
    have h := (mem_range_reverseMulCoboundary_cycle_iff (b / a)).mp ⟨c, hc⟩
    simp only [Pi.div_apply, Finset.prod_div_distrib, div_eq_one] at h
    exact h.symm

/-- A product can be represented by placing it on any one edge and placing one on the others. -/
theorem cycleGluingEquiv_symm_apply (a : A) (i : ZMod n) :
    (cycleGluingEquiv n A).symm a = QuotientGroup.mk (Pi.mulSingle i a) := by
  apply (cycleGluingEquiv n A).injective
  rw [MulEquiv.apply_symm_apply, cycleGluingEquiv_mk]
  simp

end TauCeti.DualGraph
