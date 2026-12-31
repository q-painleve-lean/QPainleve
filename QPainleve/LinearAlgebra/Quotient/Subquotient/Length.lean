/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic
public import Mathlib.RingTheory.Length
import TauCeti.RingTheory.Length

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
  have hs := (Subquotient.shortExact_restrictScalars R hu h).2.2
  have hi := TauCeti.injective_of_surjective_of_length_eq hs hfin
    (le_antisymm hlen (Module.length_le_of_surjective _ hs))
  apply le_antisymm h
  simpa [inf_eq_right.mpr hu] using
    (Subquotient.map_injective_iff (p := W) (q := P) (p' := W) (q' := Q)
      LinearMap.id le_rfl h).mp hi

end Submodule
