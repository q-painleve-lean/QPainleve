/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.RingTheory.Pure.Basic
import QPainleve.LinearAlgebra.TensorProduct.Separation

/-!
# Purity of a Laurent expansion over the coefficients

The coefficients of series linear forms detect arbitrary tensors of
a projective Laurent polynomial module. The argument does not require
faithful flatness of the completion or any Noetherian hypothesis.
-/

public section

open scoped LaurentSeries LaurentPolynomial TensorProduct
open LinearMap

namespace IsBaseChange

section

variable {R W M : Type*} [CommSemiring R] [AddCommMonoid W] [Module R W] [Module R[T;T⁻¹] W]
    [IsScalarTower R R[T;T⁻¹] W] [Module.Projective R[T;T⁻¹] W]
    [AddCommMonoid M] [Module R[T;T⁻¹] M] [Module R⸨X⸩ M] [IsScalarTower R[T;T⁻¹] R⸨X⸩ M]
    {f : W →ₗ[R[T;T⁻¹]] M} (hf : IsBaseChange R⸨X⸩ f)

include hf

/-- After tensoring over the coefficients, vanishing of every
coefficient of every series linear form detects the zero tensor. -/
theorem eq_zero_of_forall_lTensor_laurentSeries_coeff_eq_zero
    {V : Type*} [AddCommMonoid V] [Module R V] {x : V ⊗[R] W}
    (h : ∀ (a : M →ₗ[R⸨X⸩] R⸨X⸩) (k : ℤ),
      lTensor V (HahnSeries.coeff.linearMap k ∘ₗ
        (a.restrictScalars R[T;T⁻¹] ∘ₗ f).restrictScalars R) x = 0) : x = 0 := by
  let e : R[T;T⁻¹] ≃ₗ[R] ℤ →₀ R := AddMonoidAlgebra.coeffLinearEquiv R
  apply TensorProduct.eq_zero_of_forall_lTensor_coeff_eq_zero e
  intro l k
  let g := (Algebra.linearMap R[T;T⁻¹] R⸨X⸩).comp l
  have ha := h (hf.lift g) k
  rw [hf.lift_comp] at ha
  have he : FunLike.evalLinearMap R (ℤ →₀ R) k ∘ₗ e.toLinearMap ∘ₗ l.restrictScalars R =
      HahnSeries.coeff.linearMap k ∘ₗ g.restrictScalars R := by
    ext w
    change (l w).coeff k = (algebraMap R[T;T⁻¹] R⸨X⸩ (l w)).coeff k
    rw [LaurentPolynomial.algebraMap_eq_toLaurentSeries, LaurentPolynomial.coeff_toLaurentSeries]
  rwa [he]

end

variable {R W M : Type*} [CommRing R] [AddCommGroup W] [Module R W] [Module R[T;T⁻¹] W]
    [IsScalarTower R R[T;T⁻¹] W] [Module.Projective R[T;T⁻¹] W]
    [AddCommGroup M] [Module R[T;T⁻¹] M] [Module R⸨X⸩ M] [IsScalarTower R[T;T⁻¹] R⸨X⸩ M]
    {f : W →ₗ[R[T;T⁻¹]] M} (hf : IsBaseChange R⸨X⸩ f)

include hf

/-- Expansion of a projective Laurent polynomial module is a pure
injection over the coefficient ring. -/
theorem isPure_restrictScalars_of_laurentSeries
    [Module R M] [IsScalarTower R R[T;T⁻¹] M] : (f.restrictScalars R).IsPure := by
  rw [LinearMap.isPure_iff]
  intro V _ _
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply hf.eq_zero_of_forall_lTensor_laurentSeries_coeff_eq_zero
  intro a k
  rw [restrictScalars_comp, lTensor_comp_apply, lTensor_comp_apply, hx, map_zero, map_zero]

end IsBaseChange
