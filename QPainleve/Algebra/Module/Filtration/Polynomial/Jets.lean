/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Opposite
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Powers

/-! # All weighted jets from a single band of simultaneous interpolation -/

public noncomputable section

open scoped Pointwise
open Polynomial

namespace Submodule

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

local notation "z" => (X : R[X])
local notation "Pos" => {i // 0 < b i}

variable (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x)

/-- On one row, reducing a step modulo the image of the `k`th power
of the coordinate computes the interval of width `k * b i` over the base. -/
def positiveStepQuotEquiv (h : Function.Surjective fun x : M ↦ z • x)
    (i : Pos) (n : ℤ) (k : ℕ) :
    (positiveStep ha hs i n).Subquotient (z ^ k • positiveStep ha hs i n) ≃ₗ[R]
      (F i n).Subquotient (F i (n + k • b i)) :=
  subquotientEquivOfEq ((z ^ k • positiveStep ha hs i n).restrictScalars R)
    ((positiveStep ha hs i n).restrictScalars R) _ _
    (by rw [pow_smul_positiveStep ha hs h, restrictScalars_positiveStep])
    (restrictScalars_positiveStep ha hs i n)

variable {c d : ι → ℤ}
    (hd : ∀ i : {i // 0 < b i}, c i + b i ≤ d i)
    (hl : Function.Surjective (Subquotient.simultaneous (fun i ↦ F i (c i)) (fun i ↦ F i (d i))))
local notation "P" => fun i : Pos ↦ positiveStep ha hs i (c i)
local notation "E" => (⨅ i : Pos, positiveStep ha hs i (c i))

/-- For all orders at once, the leading terms on the positive rows
identify the coordinate-adic quotient of their common lattice with
the product of the weighted intervals. -/
def positiveStepJetEquiv (k : ℕ) :
    QuotSMulTop (z ^ k) ↥E ≃ₗ[R] ∀ i : Pos,
      (F i (c i)).Subquotient (F i (c i + k • b i)) :=
  ((Subquotient.quotSMulTopEquivPi (P) z hz.1 (.inr hz.2)
    (surjective_restriction_positiveStep ha hs hd hl hz.2) k).restrictScalars R).trans
      (LinearEquiv.piCongrRight fun i ↦ positiveStepQuotEquiv ha hs hz.2 i (c i) k)

@[simp]
theorem positiveStepJetEquiv_mk (k : ℕ) (x : ↥E) (i : Pos) :
    positiveStepJetEquiv ha hs hz hd hl k (Quotient.mk x) i =
      Quotient.mk (⟨x.val, (mem_positiveStep ha hs).mp ((mem_iInf _).mp x.prop i)⟩ :
        F i (c i)) := by
  change positiveStepQuotEquiv ha hs hz.2 i (c i) k
    (Subquotient.quotSMulTopEquivPi (P) z hz.1 (.inr hz.2)
      (surjective_restriction_positiveStep ha hs hd hl hz.2) k (Quotient.mk x) i) = _
  rw [Subquotient.quotSMulTopEquivPi_mk]
  exact subquotientEquivOfEq_mk _ _ _ _ _ _ _

end Submodule
