/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.LinearMap.Index
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic

/-!
# Index of a diagonal via a finite interval

Comparable diagonals detect the whole product of the intervening intervals.
The full diagonal can have infinite-dimensional source and target.
-/

public section

namespace Submodule.Subquotient

open LinearMap Module Function

section

variable {ι K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]
    {P Q : ι → Submodule K M} (h : P ≤ Q)

local notation "D" => (LinearMap.pi fun i ↦ mkQ (P i))
local notation "E" => (LinearMap.pi fun i ↦ mkQ (Q i))

include h

variable [FiniteDimensional K (ker (LinearMap.pi fun i ↦ mkQ (Q i)))]
    [FiniteDimensional K ((∀ i, M ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ mkQ (P i)))]

/-- Finiteness of the larger intersection and of the smaller diagonal's
cokernel already forces the full product of intervals to be finite. -/
theorem finite_pi_of_le :
    FiniteDimensional K (∀ i, (Q i).Subquotient (P i)) := by
  let p := LinearMap.piMap fun i ↦ factor (h i)
  have : FiniteDimensional K (ker (p ∘ₗ D)) := by
    rw [show p ∘ₗ D = E from piMap_factor_comp_pi_mkQ Q P h]
    infer_instance
  have := ((D).exact_kerCompToKer_kerToCoker p).moduleFinite
  exact Module.Finite.equiv (kerPiFactorEquiv Q P h)

/-- Without a finiteness assumption on the index set, the index difference
still measures the whole product of the intervals. -/
theorem index_pi_mkQ_eq_add_finrank :
    (E).index = (D).index + finrank K (∀ i, (Q i).Subquotient (P i)) := by
  let p := LinearMap.piMap fun i ↦ factor (h i)
  have hs : Surjective p := Surjective.piMap fun i ↦ factor_surjective (h i)
  have he : p ∘ₗ D = E := piMap_factor_comp_pi_mkQ Q P h
  have := finite_pi_of_le h
  have := Module.Finite.equiv (kerPiFactorEquiv Q P h).symm
  have : FiniteDimensional K (ker D) := Module.Finite.of_injective _
    (inclusion_injective (show ker D ≤ ker E from he ▸ ker_le_ker_comp D p))
  have : FiniteDimensional K ((∀ i, M ⧸ Q i) ⧸ LinearMap.range p) := by
    rw [range_eq_top.mpr hs]
    infer_instance
  rw [← he, index_comp, index_of_surjective hs, (kerPiFactorEquiv Q P h).finrank_eq, add_comm]

/-- Equality of indices detects equality at every coordinate. -/
theorem index_pi_mkQ_eq_iff :
    (E).index = (D).index ↔ P = Q := by
  refine ⟨fun he ↦ ?_, fun h' ↦ h' ▸ rfl⟩
  have := finite_pi_of_le h
  rw [index_pi_mkQ_eq_add_finrank h, add_eq_left, Nat.cast_eq_zero,
    Module.finrank_zero_iff] at he
  exact le_antisymm h fun i ↦ Subquotient.subsingleton_iff.mp
    (Function.surjective_eval (β := fun j ↦ (Q j).Subquotient (P j)) i).subsingleton

end

variable {ι K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (A B : ι → Submodule K V)

/-- Finite coordinate intervals compare the diagonal indices even when
the looser diagonal has nonzero cokernel. -/
theorem index_pi_mkQ_of_le [Fintype ι] (h : B ≤ A) (hl : Module.Finite K ↥(⨅ i, A i))
    (hq : Module.Finite K ((∀ i, V ⧸ A i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (A i).mkQ)))
    [∀ i, Module.Finite K ((A i).Subquotient (B i))] :
    (LinearMap.pi fun i ↦ (B i).mkQ).index = (LinearMap.pi fun i ↦ (A i).mkQ).index -
      ∑ i, (finrank K ((A i).Subquotient (B i)) : ℤ) := by
  have := finite_cokernel_pi_mkQ A B h hq
  have : FiniteDimensional K (ker (LinearMap.pi fun i ↦ (A i).mkQ)) := by
    rw [ker_pi, iInf_congr fun i ↦ ker_mkQ (A i)]
    exact hl
  rw [index_pi_mkQ_eq_add_finrank h, finrank_pi_fintype, Nat.cast_sum, add_sub_cancel_right]

end Submodule.Subquotient
