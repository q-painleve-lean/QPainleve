/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Module.Submodule.Pointwise

/-! # Laurent polynomial actions and shifts -/

public section

open LaurentPolynomial TauCeti

/-- Evaluation at the Laurent generator is the polynomial inclusion. -/
@[simp] theorem Polynomial.aeval_T_one {R : Type*} [CommSemiring R] :
    aeval (T 1 : R[T;T⁻¹]) = (toLaurentAlg : Polynomial R →ₐ[R] R[T;T⁻¹]) := by
  simpa only [laurentEval_laurentEvalEquiv_symm, laurentEvalEquiv_symm_apply,
    AlgHom.id_apply, AlgHom.id_comp] using
    (laurentEval_comp_toLaurentAlg (R := R)
      (laurentEvalEquiv.symm (AlgHom.id R R[T;T⁻¹]))).symm

open scoped Polynomial in
/-- The polynomial variable acts bijectively on every Laurent polynomial action. -/
theorem QPainleve.laurentPolynomial_X_smul_bijective {R : Type*} [CommSemiring R] (V : Type*)
    [MulAction R[X] V] [MulAction R[T;T⁻¹] V] [IsScalarTower R[X] R[T;T⁻¹] V] :
    Function.Bijective (fun x : V ↦ (Polynomial.X : R[X]) • x) := by
  simp_rw [← IsScalarTower.algebraMap_smul R[T;T⁻¹] (Polynomial.X : R[X]),
    algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
  exact (isUnit_T 1).smul_bijective

/-- Polynomial functional calculus in the action of the Laurent generator
is the restriction of the Laurent action along the polynomial inclusion. -/
@[simp] theorem Polynomial.aeval_lsmul_T_one {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M] (p : Polynomial R) (x : M) :
    aeval (Algebra.lsmul R R M (T 1 : R[T;T⁻¹])) p x = toLaurent p • x := by
  rw [aeval_algHom_apply, aeval_T_one, toLaurentAlg_apply, Algebra.lsmul_apply]

/-- Inverting the Laurent variable evaluates a polynomial at the inverse generator. -/
@[simp] theorem LaurentPolynomial.invert_toLaurent {R : Type*} [CommSemiring R]
    (p : Polynomial R) : invert p.toLaurent = Polynomial.aeval (T (-1) : R[T;T⁻¹]) p := by
  rw [← Polynomial.toLaurentAlg_apply, ← Polynomial.aeval_T_one,
    ← AlgEquiv.coe_toAlgHom, ← Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom, invert_T]

open scoped Pointwise in
/-- If the Laurent generator translates the indices of a family of submodules,
each Laurent monomial detects membership at the corresponding translated index. -/
theorem Submodule.laurentEval_T_mem_iff_of_shift {R M ι : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddGroup ι] {X : (Module.End R M)ˣ}
    {P : ι → Submodule R M} {b : ι} (hs : ∀ n, X • P n = P (n + b)) (k : ℤ) (n : ι) (x : M) :
    laurentEval (R := R) X (T k) x ∈ P (n + k • b) ↔ x ∈ P n := by
  rw [laurentEval_T, ← zpow_smul_eq_add_zsmul hs k n]
  change X ^ k • x ∈ X ^ k • P n ↔ _
  erw [Submodule.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]

open scoped Pointwise in
/-- Translation by the Laurent generator determines membership under every monomial. -/
theorem Submodule.T_smul_mem_iff_of_shift {R M ι : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]
    [AddGroup ι] {P : ι → Submodule R M} {b : ι}
    (hs : ∀ n, (T 1 : R[T;T⁻¹]) • P n = P (n + b)) (k : ℤ) (n : ι) (x : M) :
    (T k : R[T;T⁻¹]) • x ∈ P (n + k • b) ↔ x ∈ P n := by
  have h (m : ι) : LaurentPolynomial.genericUnit R • P m = P (m + b) := by
    rw [Units.smul_def, LaurentPolynomial.genericUnit_val, hs]
  rw [← zpow_smul_eq_add_zsmul h k n, ← LaurentPolynomial.genericUnit_zpow_val]
  change LaurentPolynomial.genericUnit R ^ k • x ∈ _ ↔ _
  erw [Submodule.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]
