/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.KoszulDiff
import TauCeti.RingTheory.AdicCompletion.PolynomialApproximation
public import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.RingTheory.Ideal.Quotient.Finite
public import TauCeti.Algebra.Module.FinitePresentation

/-!
# Elementary modifications along a relative parameter

Let `A` be an `R`-algebra and `t` a non-zero-divisor such that every element of
`A` is congruent to a scalar modulo `t`. A quotient supported on a thickening of
this section has a Koszul presentation. We prove injectivity for flat families
by comparing multiplication by the parameter with its nilpotent action on the
quotient factor. The finiteness argument works for arbitrary finitely generated
ideals with module-finite quotient, including nonprincipal support.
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

/-- The parameter difference is injective when the action on the coefficient
factor is regular and the action on the second factor is nilpotent. -/
theorem koszulDiff_injective_of_pow_smul_eq_zero
    (hr : IsSMulRegular (A ⊗[R] Q) t) (ht : ∀ w : Q, t ^ k • w = 0) :
    Function.Injective (koszulDiff R t Q) := by
  let f := (LinearMap.lsmul A Q t).restrictScalars R
  have hf : f ^ k = 0 := LinearMap.ext fun q ↦ by
    rw [← Module.End.restrictScalars_pow, LinearMap.restrictScalars_apply,
      Module.End.pow_apply_of_eq_smul (show LinearMap.lsmul A Q t q = t • q from rfl), ht,
      LinearMap.zero_apply]
  let g := f.baseChange A
  have hg : g ^ k = 0 := by rw [← LinearMap.baseChange_pow, hf, LinearMap.baseChange_zero]
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have hd : koszulDiff R t Q = t • (LinearMap.id : Module.End A (A ⊗[R] Q)) - g := by
    refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext₂ fun a q ↦ ?_)
    simp [g, f, TensorProduct.smul_tmul']
  rw [hd] at hu
  have he : t • u = g u := sub_eq_zero.mp hu
  have hp := (Module.End.pow_apply_of_eq_smul he.symm k).symm
  apply hr.pow k
  dsimp only
  rw [smul_zero, hp, hg, LinearMap.zero_apply]

end LinearMap

namespace Module

variable {R A Q : Type*} [CommRing A] [AddCommGroup Q] [Module A Q] {k : ℕ}

/-- A finite module supported on a thickening of a finite closed subscheme
is finite over the base, provided the defining ideal is finitely generated. -/
theorem finite_of_section [CommSemiring R] [Algebra R A]
    [Module R Q] [IsScalarTower R A Q] [Module.Finite A Q]
    (I : Ideal A) [Module.Finite A I] [Module.Finite R (A ⧸ I)]
    (ht : Module.IsTorsionBySet A Q (I ^ k : Ideal A)) : Module.Finite R Q := by
  let := ht.module
  have : IsScalarTower R (A ⧸ I ^ k) Q := ht.isScalarTower
  have : Module.Finite R (A ⧸ I ^ k) := Ideal.moduleFinite_quotient_pow I k
  have : Module.Finite (A ⧸ I ^ k) Q := Module.Finite.of_restrictScalars_finite A _ Q
  exact Module.Finite.trans (A ⧸ I ^ k) Q

/-- A finitely presented family supported on a thickening of a finite closed
subscheme is finitely presented over the ambient algebra. -/
theorem finitePresentation_of_section [CommRing R] [Algebra R A]
    [Module R Q] [IsScalarTower R A Q] [Module.FinitePresentation R Q]
    (I : Ideal A) [Module.Finite A I] [Module.Finite R (A ⧸ I)]
    (ht : Module.IsTorsionBySet A Q (I ^ k : Ideal A)) : Module.FinitePresentation A Q := by
  have : Module.Finite R (A ⧸ I ^ k) := Ideal.moduleFinite_quotient_pow I k
  have : Module.FinitePresentation A (A ⧸ I ^ k) :=
    Module.FinitePresentation.quotient (Ideal.FG.pow (Module.Finite.iff_fg.mp ‹_›))
  let := ht.module
  have : IsScalarTower R (A ⧸ I ^ k) Q := ht.isScalarTower
  have : Module.FinitePresentation (A ⧸ I ^ k) Q :=
    Module.FinitePresentation.of_restrictScalars_finitePresentation R _ Q
  exact Module.FinitePresentation.trans A Q (A ⧸ I ^ k)

end Module
