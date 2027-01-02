/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Basic

/-!
# Translating the two polynomial lattices independently

On the common Laurent module a monomial is invertible and linear for
either polynomial action. Translating one of the charts thus leaves
the other chart and the identification on the torus available unchanged.
-/

public noncomputable section

open LaurentPolynomial Submodule Module

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R[T;T⁻¹] M]
    (L : PolynomialLattices R M)

private def monomialEquiv (R M : Type*) [CommSemiring R] [AddCommMonoid M]
    [Module R[T;T⁻¹] M] (i : Fin 2) (n : ℤ) :
    letI := chartPolynomialModule R M i
    M ≃ₗ[Polynomial R] M := by
  letI := chartPolynomialModule R M i
  have : SMulCommClass R[T;T⁻¹] (Polynomial R) M :=
    ⟨fun a p x ↦ by
      rw [chartPolynomialModule_smul, chartPolynomialModule_smul, smul_comm]⟩
  exact DistribMulAction.toLinearEquiv (Polynomial R) M (genericUnit R ^ n)

/-- Multiply chart `i` by `T (n i)` in the common Laurent coordinate.
The two exponents use the same generator, even at infinity. -/
def translate (n : Fin 2 → ℤ) : PolynomialLattices R M where
  chart i :=
    letI := chartPolynomialModule R M i
    (L.chart i).map (monomialEquiv R M i (n i)).toLinearMap
  finite i := by
    let := chartPolynomialModule R M i
    have := L.finite i
    infer_instance
  projective i := by
    let := chartPolynomialModule R M i
    have := L.projective i
    exact Projective.of_equiv ((L.chart i).equivMapOfInjective _
      (monomialEquiv R M i (n i)).injective)
  localized i := by
    let := chartPolynomialModule R M i
    let e := monomialEquiv R M i (n i)
    let g := (L.chart i).equivMapOfInjective e.toLinearMap e.injective
    refine (IsLocalizedModule.comp_iff_of_bijective_right _ g.toLinearMap g.bijective).mp ?_
    have := L.localized i
    exact IsLocalizedModule.of_linearEquiv _ (L.chart i).subtype e

@[simp] theorem mem_translate_chart (n : Fin 2 → ℤ) (i : Fin 2) (x : M) :
    x ∈ (L.translate n).chart i ↔ (T (-n i) : R[T;T⁻¹]) • x ∈ L.chart i := by
  let := chartPolynomialModule R M i
  refine (mem_map_equiv (e := monomialEquiv R M i (n i)) (L.chart i)).trans ?_
  change (genericUnit R ^ n i)⁻¹ • x ∈ L.chart i ↔ _
  rw [← zpow_neg, Units.smul_def, genericUnit_zpow_val]

@[simp] theorem translate_zero : L.translate 0 = L := by
  apply PolynomialLattices.ext
  intro i
  let := chartPolynomialModule R M i
  ext x
  simp

@[simp] theorem translate_translate (n k : Fin 2 → ℤ) :
    (L.translate n).translate k = L.translate (n + k) := by
  apply PolynomialLattices.ext
  intro i
  let := chartPolynomialModule R M i
  ext x
  rw [mem_translate_chart, mem_translate_chart, mem_translate_chart, ← mul_smul,
    ← T_add, Pi.add_apply, neg_add]

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
