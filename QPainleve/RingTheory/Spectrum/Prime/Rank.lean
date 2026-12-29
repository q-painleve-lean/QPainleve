/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.LinearAlgebra.Quotient.Subquotient

/-! # Testing constant rank and vanishing of subquotients -/

public section

/-- Over a nonzero ring, for a free module the condition of finite
projectivity and given rank at every prime reduces to a dimension test. -/
theorem Module.finite_projective_rankAtStalk_iff_finrank {R L : Type*}
    [CommRing R] [Nontrivial R] [AddCommGroup L] [Module R L] [Module.Free R L] (r : ℕ) :
    (Module.Finite R L ∧ Module.Projective R L ∧
      ∀ p : PrimeSpectrum R, Module.rankAtStalk L p = r) ↔
      Module.Finite R L ∧ Module.finrank R L = r := by
  refine and_congr_right fun hf ↦ ?_
  rw [Module.rankAtStalk_eq_finrank_of_free]
  exact ⟨fun h ↦ h.2 (Classical.arbitrary _), fun h ↦ ⟨inferInstance, fun _ ↦ h⟩⟩

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Nested submodules coincide if their finite flat subquotient has rank zero everywhere. -/
theorem eq_of_rankAtStalk_subquotient_eq_zero {P Q : Submodule R M} (h : Q ≤ P)
    [Module.Finite R (P.Subquotient Q)] [Module.Flat R (P.Subquotient Q)]
    (hr : Module.rankAtStalk (R := R) (P.Subquotient Q) = 0) : P = Q :=
  le_antisymm (Subquotient.subsingleton_iff.mp
    ((Module.rankAtStalk_eq_zero_iff_subsingleton (R := R)).mp hr)) h

end Submodule
