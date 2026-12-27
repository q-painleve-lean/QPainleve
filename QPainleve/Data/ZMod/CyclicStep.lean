/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import TauCeti.Data.ZMod.FinEquiv
import Mathlib.Tactic.Ring

/-!
# Arithmetic of a cyclic step

Integer carries record wraps of a signed step. A primitive step visits every residue.
-/

public section

open Finset

namespace ZMod

variable {m : ℕ} [NeZero m] {a : ℤ}

/-- The extra carry in one further step depends only on the current residue. -/
theorem add_succ_mul_ediv (a : ℤ) (i : ZMod m) (t : ℕ) :
    (i.val + (↑(t + 1 : ℕ) : ℤ) * a) / (m : ℤ) =
    (i.val + (t : ℤ) * a) / (m : ℤ) +
      (a + (i + t * (a : ZMod m)).val) / (m : ℤ) := by
  let s := (i.val : ℤ) + t * a
  have he : ((i + t * (a : ZMod m)).val : ℤ) = s % m := by
    rw [← ZMod.val_intCast]
    simp [s]
  rw [he, add_comm _ (_ / _), ← Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr (NeZero.ne m))]
  congr 1
  push_cast
  rw [add_assoc, Int.emod_add_mul_ediv]
  unfold s
  ring

/-- The product along a primitive orbit equals the product over all residues. -/
theorem prod_range_add_mul {M : Type*} [CommMonoid M]
    (ha : IsUnit (a : ZMod m)) (i : ZMod m) (u : ZMod m → M) :
    ∏ t ∈ range m, u (i + t * (a : ZMod m)) = ∏ j, u j := by
  let e := ha.unit.mulRight.trans (Equiv.addLeft i)
  rw [← ZMod.prod_val_eq_prod_range (n := m) (fun t ↦ u (i + t * (a : ZMod m)))]
  simpa [e] using Equiv.prod_comp e u

end ZMod
