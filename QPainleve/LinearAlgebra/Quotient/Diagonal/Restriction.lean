/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Index
public import TauCeti.LinearAlgebra.End.Preserving
import TauCeti.LinearAlgebra.Submodule.Quotient
import QPainleve.LinearAlgebra.Submodule.EndPreserving

/-! # Divisibility of the diagonal index by an acting division algebra -/

public section

open LinearMap Module

namespace Subalgebra

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The dimension of a division algebra of operators preserving the steps
divides the diagonal index. The ambient module need not be finite dimensional. -/
theorem finrank_dvd_index_pi_mkQ (E : Subalgebra K (Module.End K M))
    (he : ∀ a : E, IsUnit a ∨ a = 0)
    (P : ι → Submodule K M) (hp : ∀ i, E ≤ (P i).endPreserving K) :
    (finrank K E : ℤ) ∣ (LinearMap.pi fun i ↦ (P i).mkQ).index := by
  cases subsingleton_or_nontrivial M with
  | inl h => simp [LinearMap.index_eq_finrank_sub, finrank_zero_of_subsingleton]
  | inr h =>
    let := DivisionRing.ofIsUnitOrEqZero he
    let f := LinearMap.pi fun i ↦ ((P i).ofEndPreserving (hp i)).mkQ
    let e := LinearEquiv.piCongrRight fun i ↦
      (P i).quotEquivOfEqRestrictScalars ((P i).ofEndPreserving (hp i))
        (Submodule.restrictScalars_ofEndPreserving (hp i)).symm
    refine ⟨f.index, ?_⟩
    rw [← index_equiv_comp _ e, ← f.index_restrictScalars K]
    congr 1
    ext x i
    simp [e, f]

end Subalgebra
