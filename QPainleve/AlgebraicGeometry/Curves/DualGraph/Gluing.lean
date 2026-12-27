/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Gluing
import QPainleve.Data.ZMod.Cyclic.Gauge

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
  have he := (ZMod.existsUnique_cyclicGauge_iff (isUnit_one (M := ZMod n))
    (fun _ ↦ (1 : A)) b 0 1).mpr (by simp [hb])
  refine (existsUnique_congr fun c ↦ and_congr_right fun _ ↦ ?_).mp he
  rw [funext_iff]
  exact forall_congr' fun i ↦ by
    rw [reverseMulCoboundary_cycle_apply, mul_one, div_eq_iff_eq_mul]

/-- A product can be represented by placing it on any one edge and placing one on the others. -/
theorem cycleGluingEquiv_symm_apply (a : A) (i : ZMod n) :
    (cycleGluingEquiv n A).symm a = QuotientGroup.mk (Pi.mulSingle i a) := by
  apply (cycleGluingEquiv n A).injective
  rw [MulEquiv.apply_symm_apply, cycleGluingEquiv_mk]
  simp

end TauCeti.DualGraph
