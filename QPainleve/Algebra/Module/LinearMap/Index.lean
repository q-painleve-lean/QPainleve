/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
import TauCeti.LinearAlgebra.Exact

/-!
# Index of a linear map on a binary product

A finite extra family of variables can change both kernel and cokernel.
Its effect on the index is independent of its map into the equations.
-/

public section

open Function Module Submodule

namespace LinearMap

section Ring

variable {K A H U : Type*} [Ring K] [AddCommGroup A] [Module K A]
    [AddCommGroup H] [Module K H] [AddCommGroup U] [Module K U]
    (r : A →ₗ[K] U) (t : H →ₗ[K] U)

/-- The cokernel of an enlarged source is a quotient of the original cokernel. -/
theorem finite_quotient_range_coprod [Module.Finite K (U ⧸ range r)] :
    Module.Finite K (U ⧸ range (r.coprod t)) := by
  rw [range_coprod]
  exact Module.Finite.of_surjective _ (Submodule.factor_surjective
    (show range r ≤ range r ⊔ range t from le_sup_left))

private noncomputable def quotientRangeInlEquiv (K A H : Type*) [Ring K]
    [AddCommGroup A] [Module K A] [AddCommGroup H] [Module K H] :
    ((A × H) ⧸ range (inl K A H)) ≃ₗ[K] H :=
  (Submodule.quotEquivOfEq _ _ (by rw [range_inl, ker_snd])).trans
    ((snd K A H).quotKerEquivOfSurjective snd_surjective)

/-- Adding a Noetherian module to the source of a linear map with finite kernel
preserves finiteness of the kernel. -/
theorem finite_ker_coprod [Module.Finite K (ker r)] [IsNoetherian K H] :
    Module.Finite K (ker (r.coprod t)) := by
  let i := inl K A H
  let p := r.coprod t
  have : Module.Finite K (ker (p.comp i)) := by
    rw [show p.comp i = r from coprod_inl r t]
    infer_instance
  let u := i.kerCompToKer p
  have : Module.Finite K (range u) := Module.Finite.of_surjective _ u.surjective_rangeRestrict
  have : IsNoetherian K ((A × H) ⧸ range i) :=
    isNoetherian_of_injective (quotientRangeInlEquiv K A H).toLinearMap
      (quotientRangeInlEquiv K A H).injective
  exact (i.exact_kerCompToKer_kerToCoker p).moduleFinite

end Ring

variable {K A H U : Type*} [DivisionRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup H] [Module K H] [AddCommGroup U] [Module K U]
    (r : A →ₗ[K] U) (t : H →ₗ[K] U)

/-- The extra domain contributes exactly its dimension to the index. The map
out of it can be arbitrary, including zero and maps landing in the old range. -/
theorem index_coprod [FiniteDimensional K (ker r)] [FiniteDimensional K (U ⧸ range r)]
    [FiniteDimensional K H] :
    (r.coprod t).index = r.index + finrank K H := by
  let i := inl K A H
  have hi : ker i = ⊥ := ker_inl
  let e := quotientRangeInlEquiv K A H
  let := Module.Finite.of_surjective _ e.symm.surjective
  have : Module.Finite K (ker i) := by rw [hi]; infer_instance
  let := finite_ker_coprod r t
  let := finite_quotient_range_coprod r t
  have he := index_comp (r.coprod t) i
  rw [show (r.coprod t).comp i = r from coprod_inl r t,
    index_eq_finrank_sub (f := i), hi, finrank_bot, e.finrank_eq] at he
  omega

end LinearMap
