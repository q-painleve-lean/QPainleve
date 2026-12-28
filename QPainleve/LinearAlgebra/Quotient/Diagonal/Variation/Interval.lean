/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Variation.Stability
public import QPainleve.LinearAlgebra.Submodule.RelativeDimension.Interval

/-! # Testing the stability of new steps inside old intervals -/

public section

open LinearMap Module

namespace Submodule

variable {ι Λ K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] [Fintype ι]
    {L U P Q : ι → Submodule K M} {A : Λ → Module.End K M}

/-- A finite interval test for the final stability condition. Inside
each old interval take the trace of the test subspace and intersect it
with the two candidate steps. No intermediate exchange data is used. -/
theorem HasFiniteDiagonalDefects.isIndexStable_iff_of_intervals (h : HasFiniteDiagonalDefects A P)
    (hP : ∀ i, (L i).Commensurable (P i)) (hQ : ∀ i, (L i).Commensurable (Q i))
    (hp : P ∈ Set.Icc L U) (hq : Q ∈ Set.Icc L U) :
    IsIndexStable A Q ↔
      ∀ S : Submodule K M, S ≠ ⊥ → S ≠ ⊤ → (∀ l, S ∈ (A l).invtSubmodule) →
        diagonalIndex P S + (∑ i,
          let V := (S ⊓ U i).map (L i).mkQ
          ((finrank K ↥(V ⊓ (Q i).map (L i).mkQ) : ℤ) -
            finrank K ↥(V ⊓ (P i).map (L i).mkQ))) ≤ 0 := by
  have hc (i) := (hP i).symm.trans (hQ i)
  rw [h.isIndexStable_iff hc]
  refine forall_congr' fun S ↦ ?_
  simp_rw [fun i ↦ (hP i).lengthIndex_inf_eq_sub_finrank (hQ i)
    ⟨hp.1 i, hp.2 i⟩ ⟨hq.1 i, hq.2 i⟩ S]

end Submodule
