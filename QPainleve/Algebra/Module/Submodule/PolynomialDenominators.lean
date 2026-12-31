/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Surjective

/-! # Clearing denominators by polynomials invertible at zero -/

public section

open Polynomial Module

namespace Submodule

section

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Every element can be moved into `H` by a polynomial in `T` with unit
constant term. The polynomial may depend on the element. -/
def HasPolynomialDenominators (H : Submodule R M) (T : End R M) : Prop :=
  ∀ x : M, ∃ p : R[X], IsUnit (p.eval 0) ∧ aeval T p x ∈ H

variable {P Q : Submodule R M} {T : End R M}

/-- Elementwise criterion for polynomial denominators. -/
theorem hasPolynomialDenominators_iff {H : Submodule R M} : H.HasPolynomialDenominators T ↔
    ∀ x : M, ∃ p : R[X], IsUnit (p.eval 0) ∧ aeval T p x ∈ H := Iff.rfl

/-- Two denominators can be multiplied to clear an intersection.
Only the first submodule needs to be invariant. -/
theorem HasPolynomialDenominators.inf (hp : P.HasPolynomialDenominators T)
    (hq : Q.HasPolynomialDenominators T) (ht : P ≤ P.comap T) :
    (P ⊓ Q).HasPolynomialDenominators T := by
  intro x
  obtain ⟨p, hp₀, hx⟩ := hp x
  obtain ⟨q, hq₀, hy⟩ := hq (aeval T p x)
  refine ⟨q * p, by rw [eval_mul]; exact hq₀.mul hp₀, ?_⟩
  rw [map_mul, mul_apply_eq_comp]
  exact ⟨aeval_apply_smul_mem_of_le_comap hx q T ht, hy⟩

end

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {Q : Submodule R M} {T : End R M}

/-- It suffices to cover the module by invariant submodules whose
quotients modulo `Q` are finite and carry a surjective action.
No global finite generation is needed. -/
theorem hasPolynomialDenominators_of_finite_subquotient (hq : Q ≤ Q.comap T)
    (h : ∀ x : M, ∃ P : Submodule R M, x ∈ P ∧ P ≤ P.comap T ∧
      P ≤ P.map T ⊔ Q ∧ Module.Finite R (P.Subquotient Q)) :
    Q.HasPolynomialDenominators T := by
  intro x
  obtain ⟨P, hx, hp, hs, hf⟩ := h x
  obtain ⟨p, hp₀, he⟩ := exists_eval_zero_eq_one_le_comap_aeval hp hq hs
  exact ⟨p, hp₀.symm ▸ isUnit_one, he hx⟩

end Submodule
