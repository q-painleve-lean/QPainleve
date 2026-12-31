/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Annihilator
public import QPainleve.Algebra.Module.LocalizedModule.Denominator
public import QPainleve.Algebra.Polynomial.Laurent.Torsion
import TauCeti.Algebra.Module.LocalizedModule.Kernel

/-!
# Rational spans at simultaneous Laurent bounds

Only stability under the forward shift is needed on the filtration steps.
They are subspaces over the ground field, with no Laurent module structure
assumed. The ambient module can have torsion.
-/

public section

open scoped nonZeroDivisors
open LaurentPolynomial Submodule Module

namespace IsLocalizedModule

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [Module K[T;T⁻¹] M]
    [IsScalarTower K K[T;T⁻¹] M] [AddCommGroup N] [Module K[T;T⁻¹] N]
    (f : M →ₗ[K[T;T⁻¹]] N)

/-- Rationalization is injective on a subspace exactly when the subspace
contains no nonzero vector with finite-dimensional forward orbit span. -/
theorem injOn_iff_disjoint_locallyFiniteSubmodule [IsLocalizedModule K[T;T⁻¹]⁰ f]
    (H : Submodule K M) : Set.InjOn f H ↔ Disjoint H
      (Algebra.lsmul K K M (T 1 : K[T;T⁻¹])).locallyFiniteSubmodule := by
  rw [End.locallyFiniteSubmodule_lsmul_T_one]
  have hk : LinearMap.ker f = torsion K[T;T⁻¹] M := ker_eq_torsion' K[T;T⁻¹]⁰ f
  let := Module.compHom N (algebraMap K K[T;T⁻¹])
  let : IsScalarTower K K[T;T⁻¹] N := IsScalarTower.of_compHom K K[T;T⁻¹] N
  rw [← hk, ← LinearMap.ker_restrictScalars, LinearMap.disjoint_ker_iff_injOn]
  rfl

variable {ι : Type*} [Finite ι] {P : ι → ℤ → Submodule K M}
    (ha : ∀ i, Antitone (P i))
    (hd : ∀ i n, P i n ≤ (P i n).comap (Algebra.lsmul K K M (T 1 : K[T;T⁻¹])))
    (hex : ∀ i, ⨆ n, P i n = ⊤) (r : ι → ℤ)
    (hf : ∀ i n, n < r i → FiniteDimensional K ((P i n).Subquotient (P i (n + 1))))
    {L : Type*} [CommSemiring L] [Algebra K[T;T⁻¹] L] [Module L N]
    [IsScalarTower K[T;T⁻¹] L N] [IsLocalization K[T;T⁻¹]⁰ L]

include ha hd hex hf

/-- A nonzero Laurent denominator takes a given vector into the cut. -/
theorem exists_smul_mem_intersectionStep (x : M) :
    ∃ s : K[T;T⁻¹]⁰, s • x ∈ intersectionStep P r := by
  obtain ⟨p, hp, h⟩ := End.exists_monic_aeval_mem_intersectionStep ha hd hex r hf x
  rw [Polynomial.aeval_lsmul_T_one] at h
  exact ⟨⟨Polynomial.toLaurent p, mem_nonZeroDivisors_iff_ne_zero.mpr
    (Polynomial.toLaurent_ne_zero.mpr hp.ne_zero)⟩, h⟩

/-- The finite part of a Laurent submodule spans the same rational subspace
as the original submodule. -/
theorem span_image_intersectionStep_inter (U : Submodule K[T;T⁻¹] M) :
    span L (f '' (↑(intersectionStep P r) ∩ ↑U : Set M)) = span L (f '' U) :=
  IsLocalization.span_image_inter_eq K[T;T⁻¹]⁰ f L fun x hx ↦ by
    obtain ⟨s, hs⟩ := exists_smul_mem_intersectionStep ha hd hex r hf x
    exact ⟨s, hs, U.smul_mem (s : K[T;T⁻¹]) hx⟩

/-- In particular, cutting the full inverse image recovers every rational
subspace, including for nonfaithful rationalization. -/
theorem span_image_intersectionStep_inter_preimage [IsLocalizedModule K[T;T⁻¹]⁰ f]
    (V : Submodule L N) :
    span L (f '' (↑(intersectionStep P r) ∩ f ⁻¹' V)) = V :=
  span_image_inter_preimage_eq K[T;T⁻¹]⁰ f V fun x _ ↦
    exists_smul_mem_intersectionStep ha hd hex r hf x

end IsLocalizedModule
