/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
import QPainleve.LinearAlgebra.Quotient.Subquotient.Flag
import TauCeti.RingTheory.Spectrum.Prime.Rank.Projective

/-! # Stalk ranks of intervals in scalar flags -/

public section

open Module

namespace Submodule.IsScalarFlag

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M} (H : IsScalarFlag T c d Q P F)

include H in
/-- Each interval is finite projective, of rank the sum of the corresponding
multiplicities. This includes empty intervals and stationary steps. -/
theorem finite_projective_rankAtStalk_subquotient (j k : Fin (n + 1)) :
    Module.Finite R ((F k).Subquotient (F j)) ∧
      Module.Projective R ((F k).Subquotient (F j)) ∧
      ∀ p : PrimeSpectrum R, rankAtStalk ((F k).Subquotient (F j)) p =
        ∑ i : Fin n with j ≤ i.castSucc ∧ i.succ ≤ k, d i := by
  obtain ⟨hf, hl, hr⟩ := H.monotone.finite_flat_rankAtStalk_subquotient H.finite
    (fun i ↦ by have := H.projective i; infer_instance) j k
  have he := fun p ↦ (hr p).trans (Finset.sum_congr rfl fun i _ ↦ H.rank i p)
  refine ⟨hf, (Module.projective_iff_isLocallyConstant_rankAtStalk _ _).mpr ?_, he⟩
  rw [funext he]
  exact IsLocallyConstant.const _

/-- Starting at zero, each stage is finite projective of rank the sum of
the multiplicities up to that stage. -/
theorem finite_projective_rankAtStalk (H : IsScalarFlag T c d ⊥ P F) (j : Fin (n + 1)) :
    Module.Finite R (F j) ∧ Projective R (F j) ∧
      ∀ p : PrimeSpectrum R, rankAtStalk (F j) p = ∑ i : Fin n with i.succ ≤ j, d i := by
  obtain ⟨hf, hp, hr⟩ := H.finite_projective_rankAtStalk_subquotient 0 j
  let e : (F j).Subquotient (F 0) ≃ₗ[R] F j :=
    quotEquivOfEqBot _ (by rw [H.first, comap_bot, ker_subtype])
  refine ⟨.equiv e, .of_equiv e, fun p ↦ ?_⟩
  rw [← rankAtStalk_eq_of_equiv e, hr]
  simp

include H in
/-- The subquotient between the two prescribed endpoints is finite
projective of constant rank, including for an empty flag. -/
theorem finite_projective_rankAtStalk_endpoints :
    Module.Finite R (P.Subquotient Q) ∧ Module.Projective R (P.Subquotient Q) ∧
      ∀ p : PrimeSpectrum R, rankAtStalk (P.Subquotient Q) p = ∑ i, d i := by
  have h := H.finite_projective_rankAtStalk_subquotient 0 (Fin.last n)
  rw [H.first, H.last] at h
  simpa [Fin.le_last] using h

end Submodule.IsScalarFlag
