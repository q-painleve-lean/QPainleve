/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.Quotient
import TauCeti.RingTheory.Regular.Generators

/-! # Parameters of a regular local ring -/

public section

open IsLocalRing RingTheory.Sequence

universe u

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {d : ℕ}

/-- The maximal ideal of a regular local ring of dimension `d` is generated
by a weakly regular sequence of length `d`. -/
theorem exists_parameters (hd : ringKrullDim R = d) :
    ∃ rs : List R, Ideal.ofList rs = maximalIdeal R ∧ rs.length = d ∧ IsWeaklyRegular R rs := by
  let := Ideal.Quotient.field (maximalIdeal R)
  obtain ⟨rs, hs, hr⟩ :=
    (maximalIdeal R).exists_isRegular_ofList_eq_of_isRegularLocalRing_quotient
  refine ⟨rs, hs, ?_, hr.toIsWeaklyRegular⟩
  rw [hr.length_eq_spanFinrank, hs]
  exact_mod_cast (spanFinrank_maximalIdeal (R := R)).trans hd

end IsRegularLocalRing
