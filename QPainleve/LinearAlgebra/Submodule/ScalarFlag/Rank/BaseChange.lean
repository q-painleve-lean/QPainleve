/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.BaseChange
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Rank

/-! # Ranks of stages of a scalar flag starting at zero -/

public section

open Module

namespace Submodule.IsScalarFlag

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M} (H : IsScalarFlag T c d ⊥ P F)

include H

/-- Starting at zero, each stage is finite projective of rank the sum of
the multiplicities up to that stage. -/
theorem finite_projective_rankAtStalk (j : Fin (n + 1)) :
    Module.Finite R (F j) ∧ Projective R (F j) ∧
      ∀ p : PrimeSpectrum R, rankAtStalk (F j) p = ∑ i : Fin n with i.succ ≤ j, d i := by
  obtain ⟨hf, hp, hr⟩ := H.finite_projective_rankAtStalk_subquotient 0 j
  let e : (F j).Subquotient (F 0) ≃ₗ[R] F j :=
    quotEquivOfEqBot _ (by rw [H.first, comap_bot, ker_subtype])
  refine ⟨.equiv e, .of_equiv e, fun p ↦ ?_⟩
  rw [← rankAtStalk_eq_of_equiv e, hr]
  simp

/-- A fibre of a stage has the prescribed dimension in the ambient
fibre when the upper endpoint stays embedded. -/
theorem finrank_baseChange (K : Type*) [Field K] [Algebra R K]
    (hp : (∃ i, d i ≠ 0) → Function.Injective (P.subtype.lTensor K)) (j : Fin (n + 1)) :
    finrank K ((F j).baseChange K) = ∑ i : Fin n with i.succ ≤ j, d i := by
  have h := H.baseChange K hp
  rw [baseChange_bot] at h
  have : Module.Free K ((F j).baseChange K) := Module.Free.of_divisionRing K ((F j).baseChange K)
  exact ((Module.finite_projective_rankAtStalk_iff_finrank (R := K)
    (L := (F j).baseChange K) _).mp (h.finite_projective_rankAtStalk j)).2

end Submodule.IsScalarFlag
