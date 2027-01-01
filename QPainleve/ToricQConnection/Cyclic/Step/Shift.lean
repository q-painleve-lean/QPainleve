/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Step

/-!
# Recovering cyclic steps from translated cuts

The two translations of a decreasing family determine the cyclic step
at any origin. This direction requires no commutation relation on the
operators away from the family.
-/

public section

open MonomialFiber

namespace QPainleve.ToricQConnection

variable {G X : Type*} [Group G] [MulAction G X]
    {z F : G} {m : ℕ} {a u v : ℤ} {L : ℤ → X}
    (hz : ∀ n, z • L n = L (n + m)) (hF : ∀ n, F • L n = L (n + a))
    (hb : (m : ℤ) * u + a * v = 1)

include hz hF hb in
/-- The two shift formulas on a decreasing family imply the cyclic
lattice conditions at every cut. -/
theorem hasCyclicStep_of_shift [Preorder X] (ha : Antitone L) (n : ℤ) :
    HasCyclicStep z F m a u v (L n) where
  bezout := hb
  turn := by
    rw [ordered_smul_eq_add_of_shift hz hF, mul_neg, mul_comm, neg_add_cancel, add_zero]
  step := by
    rw [parameter_smul_eq_add_one_of_shift hz hF hb]
    exact ha (by omega)

/-- Conversely a cyclic step generating the given family forces both
translations if the commutator is central and fixes the starting cut. -/
theorem HasCyclicStep.smul_eq_of_parameter_zpow [Preorder X] {k : ℤ}
    (c : HasCyclicStep z F m a u v (L k)) {p : G} (hpz : Commute p z) (hpF : Commute p F)
    (h : F * z = p * z * F) (hp : p • L k = L k)
    (he : ∀ t : ℤ, (z ^ u * F ^ v) ^ t • L k = L (k + t)) :
    (∀ n, z • L n = L (n + m)) ∧ ∀ n, F • L n = L (n + a) := by
  constructor
  · intro n
    have H := variable_smul_parameter hpz hpF h hp c.bezout c.turn (n - k)
    rwa [he, he, ← add_assoc, add_sub_cancel] at H
  · intro n
    have H := frobenius_smul_parameter hpz hpF h hp c.bezout c.turn (n - k)
    rwa [he, he, ← add_assoc, add_sub_cancel] at H

end QPainleve.ToricQConnection
