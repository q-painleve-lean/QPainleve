/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic
public import Mathlib.RingTheory.Length

/-! # Equality of nested submodules from finite colength -/

public section

namespace Submodule

/-- An inclusion is an equality if the smaller submodule has no greater
colength in a common overmodule and the larger has finite colength. -/
theorem eq_of_le_of_length_subquotient_le {R A M : Type*} [Ring R] [Ring A]
    [AddCommGroup M] [Module A M] [SMul R A] [Module R M] [IsScalarTower R A M]
    {P Q W : Submodule A M} (h : P ≤ Q) (hu : Q ≤ W)
    (hfin : Module.length R (W.Subquotient Q) ≠ ⊤)
    (hlen : Module.length R (W.Subquotient P) ≤ Module.length R (W.Subquotient Q)) :
    P = Q := by
  obtain ⟨he, hi, hs⟩ := Subquotient.shortExact_restrictScalars R hu h
  rw [Module.length_eq_add_of_exact _ _ hi hs he] at hlen
  have hz : Module.length R (Q.Subquotient P) ≤ 0 :=
    (ENat.add_le_add_iff_right hfin).mp (by rwa [zero_add])
  exact le_antisymm h (Subquotient.subsingleton_iff.mp
    (Module.length_eq_zero_iff.mp (le_bot_iff.mp hz)))

end Submodule
