/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence

/-! # Annihilators of quotients by a list of generators -/

public section

/-- Each generator lies in the radical of the annihilator of the quotient. -/
theorem Ideal.mem_radical_annihilator_quotient {R : Type*} [CommRing R] (rs : List R) :
    ∀ r ∈ rs, r ∈ (Module.annihilator R (R ⧸ Ideal.ofList rs)).radical := by
  rw [Ideal.annihilator_quotient]
  exact fun _ hr => Ideal.le_radical (Ideal.subset_span hr)
