/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.End.OrbitSpan
public import TauCeti.Algebra.Module.LocalizedModule.Kernel

/-! # Locally finite vectors and Laurent torsion -/

public section

open LaurentPolynomial Submodule

/-- Polynomial functional calculus in the action of the Laurent generator
is the restriction of the Laurent action along the polynomial inclusion. -/
@[simp] theorem Polynomial.aeval_lsmul_T_one {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M] (p : Polynomial R) (x : M) :
    aeval (Algebra.lsmul R R M (T 1 : R[T;T⁻¹])) p x = toLaurent p • x := by
  have he : aeval (T 1 : R[T;T⁻¹]) = (toLaurentAlg : Polynomial R →ₐ[R] R[T;T⁻¹]) :=
    algHom_ext (by rw [aeval_X, toLaurentAlg_apply, toLaurent_X])
  rw [aeval_algHom_apply, he, toLaurentAlg_apply, Algebra.lsmul_apply]

/-- Over a field the locally finite part of a Laurent module for the forward
shift is exactly its Laurent torsion. This holds without finite generation. -/
theorem Module.End.locallyFiniteSubmodule_lsmul_T_one {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M] :
    (Algebra.lsmul K K M (T 1 : K[T;T⁻¹])).locallyFiniteSubmodule =
      (torsion K[T;T⁻¹] M).restrictScalars K := by
  ext x
  rw [mem_locallyFiniteSubmodule, finite_span_range_iterate_iff_exists_aeval_apply_eq_zero,
    ← SetLike.mem_coe, coe_restrictScalars, SetLike.mem_coe, mem_torsion_iff]
  simp only [Polynomial.aeval_lsmul_T_one, Submonoid.smul_def]
  constructor
  · rintro ⟨p, hp, hx⟩
    exact ⟨⟨Polynomial.toLaurent p, mem_nonZeroDivisors_iff_ne_zero.mpr
      (Polynomial.toLaurent_ne_zero.mpr hp)⟩, hx⟩
  · rintro ⟨⟨f, hf⟩, hx⟩
    rw [mem_nonZeroDivisors_iff_ne_zero] at hf
    change f • x = 0 at hx
    obtain ⟨n, p, hp⟩ := exists_T_pow f
    refine ⟨p, Polynomial.toLaurent_ne_zero.mp ?_, ?_⟩
    · rw [hp]
      exact mul_ne_zero hf (isUnit_T _).ne_zero
    · rw [hp, mul_comm, mul_smul, hx, smul_zero]

open scoped nonZeroDivisors
open Module

namespace IsLocalizedModule

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [Module K[T;T⁻¹] M]
    [IsScalarTower K K[T;T⁻¹] M] [AddCommMonoid N] [Module K[T;T⁻¹] N]
    (f : M →ₗ[K[T;T⁻¹]] N)

/-- Rationalization is injective on a subspace exactly when the subspace
contains no nonzero vector with finite-dimensional forward orbit span. -/
theorem injOn_iff_disjoint_locallyFiniteSubmodule [IsLocalizedModule K[T;T⁻¹]⁰ f]
    (H : Submodule K M) : Set.InjOn f H ↔ Disjoint H
      (Algebra.lsmul K K M (T 1 : K[T;T⁻¹])).locallyFiniteSubmodule := by
  rw [End.locallyFiniteSubmodule_lsmul_T_one]
  have hk : LinearMap.ker f = torsion K[T;T⁻¹] M := ker_eq_torsion' K[T;T⁻¹]⁰ f
  let := Module.compHom N (algebraMap K K[T;T⁻¹])
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup K
  let : IsScalarTower K K[T;T⁻¹] N := IsScalarTower.of_compHom K K[T;T⁻¹] N
  rw [← hk, ← LinearMap.ker_restrictScalars, LinearMap.disjoint_ker_iff_injOn]
  rfl

end IsLocalizedModule
