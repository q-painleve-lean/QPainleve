/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.End.Annihilator
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import QPainleve.LinearAlgebra.Quotient.Subquotient.Annihilator

/-! # Clearing a finite interval by a polynomial with constant term one -/

public section

open Polynomial Module

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If the induced endomorphism is surjective on a subquotient
finitely generated over `R[X]` via that endomorphism,
a polynomial with constant term one carries the numerator into the denominator.
No surjectivity on the ambient module or the numerator is required. -/
theorem exists_eval_zero_eq_one_le_comap_aeval
    {P Q : Submodule R M} {T : End R M} (hp : P ≤ P.comap T) (hq : Q ≤ Q.comap T)
    [Module.Finite R[X] (AEval' (Subquotient.map T hp hq))]
    (hs : P ≤ P.map T ⊔ Q) :
    ∃ p : R[X], p.eval 0 = 1 ∧ P ≤ Q.comap (aeval T p) := by
  let D : End R (P.Subquotient Q) := Subquotient.map T hp hq
  have hd : Function.Surjective (aeval D (X : R[X])) := by
    rw [aeval_X]
    exact (Subquotient.map_surjective_iff ..).mpr hs
  obtain ⟨p, hp₀, he⟩ := Module.End.exists_dvd_sub_one_and_aeval_eq_zero hd
  refine ⟨p, by simpa [X_dvd_iff, sub_eq_zero, coeff_zero_eq_eval_zero] using hp₀, ?_⟩
  exact (Subquotient.aeval_map_eq_zero_iff hp hq p).mp he

end Submodule
