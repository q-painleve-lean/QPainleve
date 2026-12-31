/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Rank.Basic
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-! # Ranks of stages of a scalar flag starting at zero -/

public section

open Module TensorProduct

namespace Submodule.IsScalarFlag

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M} (H : IsScalarFlag T c d ⊥ P F)

include H

/-- The ambient fibre of a stage has the prescribed dimension if the stage
stays embedded whenever its prescribed dimension is nonzero. -/
theorem finrank_baseChange (K : Type*) [Field K] [Algebra R K] (j : Fin (n + 1))
    (hj : (∑ i : Fin n with i.succ ≤ j, d i) ≠ 0 →
      Function.Injective ((F j).subtype.lTensor K)) :
    finrank K ((F j).baseChange K) = ∑ i : Fin n with i.succ ≤ j, d i := by
  obtain ⟨hf, hp, hr⟩ := H.finite_projective_rankAtStalk j
  have he : finrank K (K ⊗[R] F j) = ∑ i : Fin n with i.succ ≤ j, d i :=
    TauCeti.Module.finrank_tensorProduct_eq_of_rankAtStalk_eq (funext hr)
  by_cases h : (∑ i : Fin n with i.succ ≤ j, d i) = 0
  · exact le_antisymm ((LinearMap.finrank_range_le ((F j).subtype.baseChange K)).trans he.le)
      (h ▸ Nat.zero_le _)
  exact ((F j).baseChangeEquivOfInjective (hj h)).finrank_eq.symm.trans he

end Submodule.IsScalarFlag
