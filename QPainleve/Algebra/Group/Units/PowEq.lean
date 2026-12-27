/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Group.Commute.Units
public import Mathlib.Logic.Equiv.Defs

/-!
# Roots of a unit in a monoid

The natural inclusion of the unit group induces an equivalence on fibres of
a positive integral power over a unit. The inverse uses `Units.ofPow`.
-/

public section

namespace Units

variable {T : Type*} [Monoid T] (d : ℕ) [NeZero d] (v : Tˣ)

/-- The roots of a unit in a monoid agree with its roots in the unit group. -/
def powEqEquiv : {u : T // u ^ d = ↑v} ≃ {u : Tˣ // u ^ d = v} where
  toFun u := ⟨Units.ofPow v u.val (NeZero.ne d) u.property, by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact u.property⟩
  invFun u := ⟨u.val, by rw [← Units.val_pow_eq_pow_val, u.property]⟩
  left_inv u := by apply Subtype.ext; rfl
  right_inv y := by apply Subtype.ext; apply Units.ext; rfl

@[simp]
theorem powEqEquiv_apply (u : {u : T // u ^ d = ↑v}) :
    ↑(powEqEquiv d v u).val = (u.val : T) := by rfl

@[simp]
theorem powEqEquiv_symm_apply (u : {u : Tˣ // u ^ d = v}) :
    ((powEqEquiv d v).symm u).val = ↑u.val := by rfl

end Units
