/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic
public import QPainleve.Algebra.Module.LinearMap.Index

/-!
# Index of a diagonal via a finite interval

A surjective diagonal at the lower bound identifies the two indices.
The full diagonal can have infinite-dimensional source and target.
-/

public section

namespace Submodule.Subquotient

open LinearMap Module

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (P Q : ι → Submodule R M)

local notation "L" => (⨅ i, P i)
local notation "U" => (⨅ i, Q i)
local notation "Δ" => (LinearMap.pi fun i ↦ mkQ (Q i))

/-- The diagonal and the interval restriction have the same kernel and
cokernel dimensions. This identity is numerical only when these dimensions
are finite. -/
theorem index_pi_mkQ_eq_restriction (h : Q ≤ P)
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ)) :
    (Δ).index = (restriction P Q).index := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub, ker_restriction, ker_pi,
    iInf_congr fun i ↦ ker_mkQ (Q i)]
  rw [(comapSubtypeEquivOfLe (show U ≤ L from iInf_mono h)).finrank_eq,
    (cokernelEquiv P Q h hs).finrank_eq]

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (A B : ι → Submodule K V)

/-- A finite-dimensional interval presents the index as a difference of
the source dimension and the sum of the individual interval dimensions. -/
theorem index_pi_mkQ [Fintype ι] (h : B ≤ A)
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (A i).mkQ))
    [Module.Finite K ↥(⨅ i, A i)] [∀ i, Module.Finite K ((A i).Subquotient (B i))] :
    (LinearMap.pi fun i ↦ (B i).mkQ).index =
      (finrank K ↥(⨅ i, A i) : ℤ) - ∑ i, (finrank K ((A i).Subquotient (B i)) : ℤ) := by
  rw [index_pi_mkQ_eq_restriction A B h hs, index_eq_of_finiteDimensional,
    finrank_pi_fintype, Nat.cast_sum]

/-- Finite coordinate intervals compare the diagonal indices even when
the looser diagonal has nonzero cokernel. -/
theorem index_pi_mkQ_of_le [Fintype ι] (h : B ≤ A) (hl : Module.Finite K ↥(⨅ i, A i))
    (hq : Module.Finite K ((∀ i, V ⧸ A i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (A i).mkQ)))
    [∀ i, Module.Finite K ((A i).Subquotient (B i))] :
    (LinearMap.pi fun i ↦ (B i).mkQ).index = (LinearMap.pi fun i ↦ (A i).mkQ).index -
      ∑ i, (finrank K ((A i).Subquotient (B i)) : ℤ) := by
  let p := LinearMap.piMap fun i ↦ factor (h i)
  let f := LinearMap.pi fun i ↦ (B i).mkQ
  have hs : Function.Surjective p := Function.Surjective.piMap fun i ↦ factor_surjective (h i)
  let e := kerPiFactorEquiv A B h
  have hp : Module.Finite K p.ker := Module.Finite.equiv e.symm
  have hk : Module.Finite K (ker f) := by
    rw [show ker f = ⨅ i, B i by rw [ker_pi, iInf_congr fun i ↦ ker_mkQ (B i)]]
    exact Module.Finite.of_injective _ (inclusion_injective (iInf_mono h))
  have hqp : Module.Finite K ((∀ i, V ⧸ A i) ⧸ LinearMap.range p) := by
    rw [range_eq_top.mpr hs]
    infer_instance
  have hu : Module.Finite K ((∀ i, V ⧸ A i) ⧸ LinearMap.range (p ∘ₗ f)) := by
    change Module.Finite K ((∀ i, V ⧸ A i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (A i).mkQ))
    infer_instance
  have := finite_cokernel_of_comp_surjective f p hs
  change f.index = (p ∘ₗ f).index - _
  rw [index_comp, index_of_surjective hs, e.finrank_eq, finrank_pi_fintype, Nat.cast_sum]
  omega

end Submodule.Subquotient
