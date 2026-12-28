/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Ring.CompTypeclasses
public import Mathlib.RingTheory.Localization.Defs

/-! # Composition of a localization morphism with the source structure map -/

public section

namespace IsLocalization

variable {R A S B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring S] [CommSemiring B]
    [Algebra R S] [Algebra A B] {p : Submonoid R} {q : Submonoid A}
    [IsLocalization p S] [IsLocalization q B] {σ : R →+* A}

/-- The induced morphism of localizations extends the original ring map, as
a composition triple for base change of semilinear maps. -/
theorem map_compTriple (h : p ≤ q.comap σ) :
    RingHomCompTriple (algebraMap R S) (IsLocalization.map B σ h) ((algebraMap A B).comp σ) :=
  ⟨IsLocalization.map_comp h⟩

end IsLocalization
