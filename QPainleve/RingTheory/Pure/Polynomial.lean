/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Pure.Basic
public import Mathlib.RingTheory.Polynomial.ContentIdeal
import TauCeti.Algebra.Polynomial.Module.Regular
import Mathlib.Algebra.Polynomial.Module.TensorProduct

/-! # Purity of polynomial multiplication and the coefficient ideal -/

public section

open TensorProduct

namespace Polynomial

variable {R : Type*} [CommRing R] (p : R[X])

/-- After tensoring polynomial multiplication with a coefficient module,
injectivity is detected by the common kernel of the coefficients. -/
theorem injective_lTensor_lsmul_iff (M : Type*) [AddCommGroup M] [Module R M] :
    Function.Injective ((Algebra.lsmul R R R[X] p).lTensor M) ↔
      ∀ x : M, (∀ i, p.coeff i • x = 0) → x = 0 := by
  rw [LinearMap.lTensor_inj_iff_rTensor_inj, ← PolynomialModule.isSMulRegular_iff]
  let e := PolynomialModule.polynomialTensorProductLEquivPolynomialModule R M
  have he : IsSMulRegular (R[X] ⊗[R] M) p ↔ IsSMulRegular (PolynomialModule R M) p :=
    Equiv.isSMulRegular_congr (e := e.toEquiv) (map_smul e p)
  rw [← he]
  change _ ↔ Function.Injective (fun x : R[X] ⊗[R] M ↦ p • x)
  simp only [AlgebraTensorModule.smul_eq_lsmul_rTensor]

/-- Multiplication by a polynomial is universally injective over the
coefficient ring exactly when its coefficients generate the unit ideal. -/
theorem isPure_lsmul_iff_contentIdeal_eq_top :
    (Algebra.lsmul R R R[X] p).IsPure ↔ p.contentIdeal = ⊤ := by
  constructor
  · intro h
    apply (Ideal.eq_top_iff_one _).mpr
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    apply (injective_lTensor_lsmul_iff p (R ⧸ p.contentIdeal)).mp (h.lTensor_injective _)
    intro i
    rw [map_one, Algebra.smul_def, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (p.coeff_mem_contentIdeal i)
  · intro h
    rw [LinearMap.isPure_iff]
    intro M _ _
    apply (injective_lTensor_lsmul_iff p M).mpr
    intro x hx
    have hle : p.contentIdeal ≤ LinearMap.ker (LinearMap.toSpanSingleton R M x) := by
      rw [contentIdeal_def, Ideal.span_le]
      intro a ha
      obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp ha
      exact hx i
    have h1 : (1 : R) ∈ p.contentIdeal := by rw [h]; exact Submodule.mem_top
    simpa using show (1 : R) • x = 0 from hle h1

end Polynomial
