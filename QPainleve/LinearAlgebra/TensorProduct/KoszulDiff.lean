/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.KoszulDiff
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
import TauCeti.RingTheory.AdicCompletion.PolynomialApproximation
import TauCeti.LinearAlgebra.End.Basic

/-!
# Koszul differential along a relative parameter

Let `A` be an `R`-algebra and `t` a non-zero-divisor such that every element of
`A` is congruent to a scalar modulo `t`. A quotient supported set-theoretically on
this section has a Koszul presentation. We prove injectivity for flat families
by comparing multiplication by the parameter with its locally nilpotent action on the
quotient factor.
-/

public section

open scoped TensorProduct

open TauCeti

namespace LinearMap

variable {R A Q : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup Q] [Module R Q] [Module A Q] [IsScalarTower R A Q] {t : A}

/-- Polynomial approximation gives the single relation in the induced presentation
of a module supported set-theoretically on the section. -/
theorem range_koszulDiff_of_section
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    (ht : ∀ w : Q, ∃ k : ℕ, t ^ k • w = 0) :
    (koszulDiff R t Q).range = ((LinearMap.id : Q →ₗ[R] Q).liftBaseChange A).ker := by
  refine range_koszulDiff_eq_ker fun a q ↦ ?_
  obtain ⟨k, hk⟩ := ht q
  obtain ⟨p, b, hb⟩ := Polynomial.exists_pow_dvd_sub_aeval_of_surjective hs a k
  have he := aeval_tmul_sub_mem_range_koszulDiff (z := t) p q
  have hp := Submodule.smul_mem _ b (aeval_tmul_sub_mem_range_koszulDiff (z := t)
    (Polynomial.X ^ k : Polynomial R) q)
  rw [← sub_add_cancel a (Polynomial.aeval t p), hb, mul_comm (t ^ k)]
  simpa [TensorProduct.add_tmul, add_smul, mul_smul, hk, TensorProduct.smul_tmul', add_sub_assoc]
    using add_mem hp he

/-- The parameter difference is injective when the action on the coefficient
factor is regular and the action on the second factor is locally nilpotent. -/
theorem koszulDiff_injective_of_pow_smul_eq_zero
    (hr : IsSMulRegular (A ⊗[R] Q) t) (ht : ∀ w : Q, ∃ k : ℕ, t ^ k • w = 0) :
    Function.Injective (koszulDiff R t Q) := by
  let f := (LinearMap.lsmul A Q t).restrictScalars R
  let g := f.baseChange A
  have kill (u : A ⊗[R] Q) : ∃ k : ℕ, (g ^ k) u = 0 := by
    induction u using TensorProduct.inductionOn with
    | tmul a q =>
      obtain ⟨k, hk⟩ := ht q
      refine ⟨k, ?_⟩
      rw [← LinearMap.baseChange_pow, baseChange_tmul,
        ← Module.End.restrictScalars_pow, LinearMap.restrictScalars_apply,
        Module.End.pow_apply_of_eq_smul (show LinearMap.lsmul A Q t q = t • q from rfl),
        hk, TensorProduct.tmul_zero]
    | add u v hu hv =>
      obtain ⟨i, hi⟩ := hu
      obtain ⟨j, hj⟩ := hv
      refine ⟨i + j, ?_⟩
      rw [map_add, pow_add, mul_apply_eq_comp _ _ v, hj, map_zero, add_zero,
        ← pow_add, add_comm, pow_add, mul_apply_eq_comp, hi, map_zero]
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  -- The imported definition is opaque, so use its public pure-tensor formula.
  have he : koszulDiff R t Q u = t • u - g u := by
    clear hu
    induction u using TensorProduct.inductionOn with
    | tmul a q => simp [g, f, TensorProduct.smul_tmul']
    | add u v hu hv => rw [map_add, hu, hv, smul_add, map_add, sub_add_sub_comm]
  rw [he] at hu
  obtain ⟨k, hk⟩ := kill u
  apply hr.pow k
  dsimp only
  rw [smul_zero, ← Module.End.pow_apply_of_eq_smul (sub_eq_zero.mp hu).symm k, hk]

end LinearMap
