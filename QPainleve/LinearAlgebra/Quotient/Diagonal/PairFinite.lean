/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Pair
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Defects

/-! # Finite codimension for pairs of rows of a diagonal -/

public section

open LinearMap Module

namespace Submodule

/-- Two distinct rows of a diagonal with finite cokernel have sum of
finite codimension, also for an infinite family of rows. -/
theorem finite_quotient_sup_of_finite_cokernel_pi_mkQ {ι R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] (P : ι → Submodule R M)
    (hc : Module.Finite R ((∀ i, M ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (P i).mkQ)))
    {a b : ι} (hab : a ≠ b) : Module.Finite R (M ⧸ (P a ⊔ P b)) := by
  classical
  let Q : ι → Submodule R M := fun i ↦ if i = a ∨ i = b then P i else ⊤
  have ht (i : ι) (hi : i ≠ a) (hj : i ≠ b) : Q i = ⊤ := by simp [Q, hi, hj]
  have hle : P ≤ Q := fun i ↦ by unfold Q; split <;> simp
  have : ∀ i, Subsingleton ((P i).Subquotient (Q i)) :=
    fun i ↦ Subquotient.subsingleton_iff.mpr (hle i)
  have := Subquotient.finite_cokernel_pi_mkQ_of_subquotient P Q hc
  have he := Module.Finite.equiv (cokernelPiMkQEquivOfPair Q hab ht)
  rwa [show Q a = P a by simp [Q], show Q b = P b by simp [Q]] at he

end Submodule
