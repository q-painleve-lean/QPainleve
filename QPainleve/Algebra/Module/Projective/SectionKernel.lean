/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.KoszulDiff
import TauCeti.LinearAlgebra.LinearMap.BaseChange
import TauCeti.RingTheory.AdicCompletion.PolynomialApproximation
import TauCeti.Algebra.Module.Torsion.Finite
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.RingTheory.Ideal.Quotient.Finite
public import Mathlib.Algebra.Module.FinitePresentation

/-!
# Elementary modifications along a relative parameter

Let `A` be an `R`-algebra and `t` a non-zero-divisor such that every element of
`A` is congruent to a scalar modulo `t`. A quotient supported on a thickening of
this section has a Koszul presentation. We prove injectivity for flat families
by comparing multiplication by the parameter with its nilpotent action on the
quotient factor.
-/

public section

open scoped TensorProduct

open TauCeti

namespace LinearMap

variable {R A M Q : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup Q] [Module R Q] [Module A Q] [IsScalarTower R A Q] {t : A} {k : ℕ}

/-- Polynomial approximation gives the single relation in the induced presentation
of a module supported on any finite thickening of a section. -/
theorem range_koszulDiff_of_section
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    (ht : ∀ w : Q, t ^ k • w = 0) :
    (koszulDiff R t Q).range = ((LinearMap.id : Q →ₗ[R] Q).liftBaseChange A).ker := by
  refine range_koszulDiff_eq_ker fun a q ↦ ?_
  obtain ⟨p, b, hb⟩ := Polynomial.exists_pow_dvd_sub_aeval_of_surjective hs a k
  have he := aeval_tmul_sub_mem_range_koszulDiff (z := t) p q
  have hp := Submodule.smul_mem _ b (aeval_tmul_sub_mem_range_koszulDiff (z := t)
    (Polynomial.X ^ k : Polynomial R) q)
  rw [← sub_add_cancel a (Polynomial.aeval t p), hb, mul_comm (t ^ k)]
  simpa [TensorProduct.add_tmul, add_smul, mul_smul, ht, TensorProduct.smul_tmul', add_sub_assoc]
    using add_mem hp he

/-- On a relatively flat family killed by a parameter power, the difference
between multiplication on the coefficient and module factors is injective
whenever the parameter is regular on the coefficient algebra. -/
theorem koszulDiff_injective_of_pow_smul_eq_zero [Module.Flat R Q]
    (hr : IsLeftRegular t) (ht : ∀ w : Q, t ^ k • w = 0) :
    Function.Injective (koszulDiff R t Q) := by
  let f : Module.End R Q := Algebra.lsmul R R Q t
  have hf : f ^ k = 0 := LinearMap.ext fun q ↦ by simp [f, ← map_pow, ht]
  let g := f.baseChange A
  have hg : g ^ k = 0 := by rw [← LinearMap.baseChange_pow, hf, LinearMap.baseChange_zero]
  have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := Q)
    (mulLeft R (t ^ k)) (hr.pow k)
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have hd : koszulDiff R t Q = t • (LinearMap.id : Module.End A (A ⊗[R] Q)) - g := by
    refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext₂ fun a q ↦ ?_)
    simp [g, f, TensorProduct.smul_tmul']
  rw [hd] at hu
  have he : t • u = g u := sub_eq_zero.mp hu
  have hp := (Module.End.pow_apply_of_eq_smul he.symm k).symm
  apply hi
  rw [map_zero]
  change ((Algebra.lsmul R R A (t ^ k)).rTensor Q) u = 0
  rw [← TensorProduct.AlgebraTensorModule.smul_eq_lsmul_rTensor, hp, hg]
  rfl

/-- A finite module annihilated by any power of a section parameter is already finite
over the base. This does not require the parameter to be regular. -/
theorem _root_.Module.finite_of_section [Module.Finite A Q]
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    (ht : ∀ w : Q, t ^ k • w = 0) : Module.Finite R Q := by
  let I : Ideal A := Ideal.span {t}
  have : Module.Finite R (A ⧸ I) := Module.Finite.of_surjective
    (Algebra.linearMap R (A ⧸ I)) hs
  have : Module.Finite R (A ⧸ Ideal.span {t ^ k}) := by
    rw [← Ideal.span_singleton_pow]
    exact Ideal.moduleFinite_quotient_pow I k
  exact Module.IsTorsionBy.finite_of_finite_quotient (f := t ^ k) ht

/-- A finitely presented family supported on a section thickening stays finitely
presented over the ambient algebra, even for a nonregular equation. -/
theorem _root_.Module.finitePresentation_of_section [Module.FinitePresentation R Q]
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    (ht : ∀ w : Q, t ^ k • w = 0) : Module.FinitePresentation A Q := by
  refine Module.finitePresentation_of_surjective _
    (LinearMap.liftBaseChange_surjective A (l := (LinearMap.id : Q →ₗ[R] Q))
      Function.surjective_id) ?_
  rw [← range_koszulDiff_of_section hs ht]
  exact Submodule.fg_range _

end LinearMap
