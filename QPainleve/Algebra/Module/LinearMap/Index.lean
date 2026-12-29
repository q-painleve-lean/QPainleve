/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
public import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.Exact

/-!
# Kernels and indices of linear maps

A finite extra family of variables can change both kernel and cokernel.
Its effect on the index is independent of its map into the equations.
-/

public section

open Function Module Submodule

namespace LinearMap

/-- A positive index forces the kernel to have positive finite rank,
even with the totalized dimension convention for the cokernel. -/
theorem finrank_ker_pos_of_index_pos {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} (h : 0 < f.index) : 0 < finrank R f.ker := by
  rw [index_eq_finrank_sub] at h
  omega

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
  let e := (Function.Exact.inl_snd (R := K) (M := A) (N := H)).linearEquivOfSurjective
    snd_surjective
  have : IsNoetherian K ((A × H) ⧸ range i) :=
    isNoetherian_of_injective e.toLinearMap e.injective
  exact (i.exact_kerCompToKer_kerToCoker p).moduleFinite

end Ring

variable {K A H U : Type*} [DivisionRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup H] [Module K H] [AddCommGroup U] [Module K U]
    (r : A →ₗ[K] U) (t : H →ₗ[K] U)

/-- The extra domain contributes exactly its dimension to the index. The map
out of it can be arbitrary, including zero and maps landing in the old range. -/
@[simp] theorem index_coprod [FiniteDimensional K (ker r)] [FiniteDimensional K (U ⧸ range r)]
    [FiniteDimensional K H] :
    (r.coprod t).index = r.index + finrank K H := by
  let i := inl K A H
  have hi : ker i = ⊥ := ker_inl
  let e := (Function.Exact.inl_snd (R := K) (M := A) (N := H)).linearEquivOfSurjective
    snd_surjective
  let := Module.Finite.of_surjective _ e.symm.surjective
  have : Module.Finite K (ker i) := by rw [hi]; infer_instance
  let := finite_ker_coprod r t
  let := finite_quotient_range_coprod r t
  have he := index_comp (r.coprod t) i
  rw [show (r.coprod t).comp i = r from coprod_inl r t,
    index_eq_finrank_sub (f := i), hi, finrank_bot, e.finrank_eq] at he
  omega

/-- Finite kernels and cokernels are preserved under composition, and the indices add. -/
theorem finite_and_index_comp {A B C : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    (g : B →ₗ[K] C) (f : A →ₗ[K] B)
    (hg : Module.Finite K (ker g)) (hg' : Module.Finite K (C ⧸ range g))
    (hf : Module.Finite K (ker f)) (hf' : Module.Finite K (B ⧸ range f)) :
    Module.Finite K (ker (g ∘ₗ f)) ∧ Module.Finite K (C ⧸ range (g ∘ₗ f)) ∧
      (g ∘ₗ f).index = g.index + f.index := by
  refine ⟨?_, ?_, index_comp g f⟩
  · rw [ker_comp]
    infer_instance
  · rw [range_comp]
    infer_instance

/-- A finite string of maps with finite kernels and cokernels again has finite
kernel and cokernel, and its index is additive along the string. -/
theorem finite_and_index_compFin {n : ℕ} (X : Fin (n + 1) → Type*)
    [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    (f : ∀ i : Fin n, X i.succ →ₗ[K] X i.castSucc)
    (hk : ∀ i, Module.Finite K (ker (f i)))
    (hc : ∀ i, Module.Finite K (X i.castSucc ⧸ range (f i))) :
    Module.Finite K (ker (compFin X f)) ∧ Module.Finite K (X 0 ⧸ range (compFin X f)) ∧
      (compFin X f).index = ∑ i, (f i).index := by
  induction n with
  | zero =>
    rw [compFin_zero, ker_id, range_id, index_id, Finset.univ_eq_empty, Finset.sum_empty]
    exact ⟨inferInstance, inferInstance, rfl⟩
  | succ n ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (fun i ↦ X i.succ) (fun i ↦ f i.succ)
      (fun i ↦ hk i.succ) (fun i ↦ hc i.succ)
    rw [compFin_succ, Fin.sum_univ_succ, ← h₃]
    exact finite_and_index_comp (f 0) _ (hk 0) (hc 0) h₁ h₂

variable {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Passing to a quotient by a finite-dimensional invariant subspace preserves
the index. Only finiteness of the original kernel and cokernel is needed. -/
theorem finite_and_index_eq_of_surjective_intertwiner {s : End K M} {t : End K N}
    {p : M →ₗ[K] N} (hp : Surjective p) (h : p ∘ₗ s = t ∘ₗ p)
    [Module.Finite K (ker p)] [Module.Finite K (ker s)] [Module.Finite K (M ⧸ range s)] :
    Module.Finite K (ker t) ∧ Module.Finite K (N ⧸ range t) ∧ s.index = t.index := by
  have hr := range_eq_top.mpr hp
  have : Module.Finite K (N ⧸ range p) := by rw [hr]; infer_instance
  have : Module.Finite K (N ⧸ range t) := by
    rw [← range_comp_of_range_eq_top t hr, ← h, range_comp]
    infer_instance
  have he : ker t = (ker (p ∘ₗ s)).map p := by
    rw [h, ker_comp, map_comap_eq, hr, top_inf_eq]
  have : Module.Finite K (ker t) := by
    rw [he, ker_comp]
    infer_instance
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hi := congrArg LinearMap.index h
  rw [index_comp, index_comp] at hi
  omega

end LinearMap
