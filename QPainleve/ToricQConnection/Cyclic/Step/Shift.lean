/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Step

/-!
# Recovering cyclic steps from translated cuts

The two translations of a family and a single inclusion determine the
cyclic step at the chosen origin. This direction requires no commutation
relation on the operators away from the family.
-/

public section

open MonomialFiber

namespace QPainleve.ToricQConnection

variable {G X : Type*} [Group G] [MulAction G X]
    {z F : G} {m : ℕ} {a u v : ℤ} {L : ℤ → X}
    (hz : ∀ n, z • L n = L (n + m)) (hF : ∀ n, F • L n = L (n + a))
    (hb : (m : ℤ) * u + a * v = 1)

include hz hF hb in
/-- The two shifts and the single inclusion at a cut give a cyclic step there. -/
theorem hasCyclicStep_of_shift [Preorder X] {n : ℤ} (hstep : L (n + 1) ≤ L n) :
    HasCyclicStep z F m a u v (L n) where
  bezout := hb
  turn := by
    rw [ordered_smul_eq_add_of_shift hz hF, mul_neg, mul_comm, neg_add_cancel, add_zero]
  step := by
    rw [parameter_smul_eq_add_one_of_shift hz hF hb]
    exact hstep

end QPainleve.ToricQConnection
