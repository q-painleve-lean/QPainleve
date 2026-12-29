/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Ideal.Colon

/-! # Testing radical containment on a list of generators -/

public section

namespace Ideal

variable {R : Type*} [CommRing R]

/-- Every generator acts nilpotently on the quotient precisely when the
radical of the generated ideal is contained in the radical of the divisor ideal. -/
theorem forall_mem_radical_annihilator_quotient_iff (rs : List R) (I : Ideal R) :
    (∀ r ∈ rs, r ∈ (Module.annihilator R (R ⧸ I)).radical) ↔
      (ofList rs).radical ≤ I.radical := by
  rw [annihilator_quotient, radical_le_radical_iff, ofList, span_le]
  rfl

end Ideal
