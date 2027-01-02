/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Rank.Basic

/-! # Flag quotients on a submodule meeting all classes -/

public section

open Module

namespace Submodule.IsScalarFlag

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M} (H : IsScalarFlag T c d Q P F)
    {U : Submodule R M}

include H

/-- The quotient on the test submodule by each flag condition has
the prescribed complementary rank as soon as the test submodule meets
every class modulo that particular stage. Invariance is unnecessary. -/
theorem finite_projective_rankAtStalk_quotient_comap_subtype (j : Fin (n + 1))
    (hu : U ⊔ F j = P) :
    Module.Finite R (U ⧸ (F j).comap U.subtype) ∧ Projective R (U ⧸ (F j).comap U.subtype) ∧
      ∀ p : PrimeSpectrum R, rankAtStalk (U ⧸ (F j).comap U.subtype) p =
        ∑ i : Fin n with j ≤ i.castSucc, d i := by
  have he := LinearMap.quotientInfEquivSupQuotient U (F j)
  rw [comap_subtype_self, top_inf_eq, hu] at he
  have ht := H.finite_projective_rankAtStalk_subquotient j (Fin.last n)
  rw [H.last] at ht
  obtain ⟨hf, hp, hr⟩ := ht
  refine ⟨.equiv he.symm, .of_equiv he.symm, fun p ↦ ?_⟩
  rw [← rankAtStalk_eq_of_equiv he.symm]
  simpa only [Fin.le_last, and_true] using hr p

end Submodule.IsScalarFlag
