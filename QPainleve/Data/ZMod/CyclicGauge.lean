/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import QPainleve.AlgebraicGeometry.Curves.DualGraph.Gluing

/-!
# Diagonal changes of basis on a cycle

For unit step `a`, weights on the arrows `i → i + a` are equivalent under a
vertex rescaling exactly when their products agree.
-/

public section

namespace ZMod

variable {m : ℕ} [NeZero m] {G : Type*} [CommGroup G]

/-- Rescaling between two systems of arrow weights exists and is unique with a prescribed
value at a base vertex precisely when the two products agree. -/
theorem existsUnique_cyclicGauge_iff {a : ZMod m} (ha : IsUnit a)
    (u v : ZMod m → G) (b : ZMod m) (t : G) :
    (∃! g : ZMod m → G, g b = t ∧ ∀ i, g (i + a) * u i = v i * g i) ↔
      ∏ i, u i = ∏ i, v i := by
  let e := ha.unit.mulRight.trans (Equiv.addLeft b)
  have he (j : ZMod m) : e (j + 1) = e j + a := by
    simp [e, add_mul, add_assoc]
  rw [← Equiv.prod_comp e u, ← Equiv.prod_comp e v,
    TauCeti.DualGraph.prod_eq_prod_iff_exists_unique_rescaling]
  refine Equiv.existsUnique_congr (e.symm.arrowCongr (Equiv.divRight t)) fun g ↦ ?_
  change (g b = t ∧ _) ↔ g (e 0) / t = 1 ∧
    ∀ i, v (e i) = u (e i) * (g (e (i + 1)) / t / (g (e i) / t))
  have h0 : e 0 = b := by simp [e]
  rw [h0, div_eq_one]
  refine and_congr_right fun _ ↦ e.forall_congr_right.symm.trans (forall_congr' fun i ↦ ?_)
  rw [he, div_div_div_cancel_right, ← mul_div_assoc, eq_div_iff_mul_eq',
    mul_comm (u _), eq_comm]

end ZMod
