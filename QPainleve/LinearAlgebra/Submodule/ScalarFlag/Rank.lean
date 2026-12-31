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

include H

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

end Submodule.IsScalarFlag
