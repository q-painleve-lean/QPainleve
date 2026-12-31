/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
public import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.Algebra.Module.LinearMap.Index
import TauCeti.Algebra.Module.SnakeLemma
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.Pi
import TauCeti.RingTheory.Finiteness.Finsupp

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

section Snake

variable {K : Type*} [Field K]
    {U V D L M N : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup D]
    [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    [Module K U] [Module K V] [Module K D] [Module K L] [Module K M] [Module K N]
    {f₁ : U →ₗ[K] V} {f₂ : V →ₗ[K] D} {g₁ : L →ₗ[K] M} {g₂ : M →ₗ[K] N}
    {i₁ : U →ₗ[K] L} {i₂ : V →ₗ[K] M} {i₃ : D →ₗ[K] N}
    [FiniteDimensional K (ker i₂)] [FiniteDimensional K (M ⧸ range i₂)]

/-- With finite middle defects, the left cokernel is finite exactly when the right
kernel is. Only the two inner endpoint conditions on the exact rows are needed. -/
theorem finiteDimensional_coker₁_iff_ker₃_of_exact
    (hf : Function.Exact f₁ f₂) (hg : Function.Exact g₁ g₂)
    (hf₂ : Surjective f₂) (hg₁ : Function.Injective g₁)
    (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) :
    FiniteDimensional K (L ⧸ range i₁) ↔ FiniteDimensional K (ker i₃) :=
  ⟨fun _ ↦ finiteDimensional_ker₃_of_finiteDimensional_ker₂_coker₁ hf hg hf₂ hg₁ h₁ h₂,
    fun _ ↦ finiteDimensional_coker₁_of_finiteDimensional_ker₃_coker₂ hf hg hf₂ hg₁ h₁ h₂⟩

/-- For a map of short exact rows with finite middle defects, the left kernel and
right cokernel are finite. The other two defects are finite simultaneously, and
in that case the middle index is the sum of the outer indices. -/
theorem finiteDimensional_and_index_of_shortExact
    (hf : Function.Exact f₁ f₂) (hg : Function.Exact g₁ g₂)
    (hf₁ : Function.Injective f₁) (hf₂ : Surjective f₂)
    (hg₁ : Function.Injective g₁) (hg₂ : Surjective g₂)
    (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) :
    FiniteDimensional K (ker i₁) ∧ FiniteDimensional K (N ⧸ range i₃) ∧
    (FiniteDimensional K (L ⧸ range i₁) ↔ FiniteDimensional K (ker i₃)) ∧
    (FiniteDimensional K (L ⧸ range i₁) → i₂.index = i₁.index + i₃.index) := by
  have hk₁ := finiteDimensional_ker₁_of_finiteDimensional_ker₂ hf₁ h₁
  have hc₃ := finiteDimensional_coker₃_of_finiteDimensional_coker₂ hg₂ h₂
  have he := finiteDimensional_coker₁_iff_ker₃_of_exact hf hg hf₂ hg₁ h₁ h₂
  refine ⟨hk₁, hc₃, he, fun hc₁ ↦ ?_⟩
  have := he.mp hc₁
  exact index_eq_add_of_exact hf hg hf₁ hf₂ hg₁ hg₂ h₁ h₂

end Snake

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
    have := hk 0
    have := hc 0
    let g := compFin (n := n) (fun i ↦ X i.succ) (fun i ↦ f i.succ)
    exact ⟨Module.Finite.ker_comp g (f 0), Module.Finite.quotient_range_comp g (f 0),
      index_comp (f 0) g⟩

variable {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Intertwining by a map with finite-dimensional kernel and cokernel preserves
the index and finiteness of both defects. The intertwiner need not be surjective. -/
theorem finite_and_index_eq_of_finite_ker_and_coker_intertwiner {s : End K M} {t : End K N}
    {p : M →ₗ[K] N} (h : p ∘ₗ s = t ∘ₗ p)
    [Module.Finite K (ker p)] [Module.Finite K (N ⧸ range p)]
    [Module.Finite K (ker s)] [Module.Finite K (M ⧸ range s)] :
    Module.Finite K (ker t) ∧ Module.Finite K (N ⧸ range t) ∧ s.index = t.index := by
  have hc := Module.Finite.quotient_range_comp s p
  have hk := Module.Finite.ker_comp s p
  rw [h] at hc hk
  have : Module.Finite K (N ⧸ range t) :=
    Module.Finite.of_surjective _ (Submodule.factor_surjective (range_comp_le_range p t))
  have : Module.Finite K (ker t) := (p.exact_kerCompToKer_kerToCoker t).moduleFinite
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hi := congrArg LinearMap.index h
  rw [index_comp, index_comp] at hi
  omega

variable {ι R W : Type*} {T : ι → Type*} [Ring R]
    [AddCommGroup W] [Module R W] [∀ i, AddCommGroup (T i)] [∀ i, Module R (T i)]

/-- Grouping the equations in two blocks preserves finiteness of both
defects and the index. No finiteness of the indexing set is required. -/
theorem finite_iff_and_index_pi_of_partition (p : ι → Prop) (a : ∀ i, W →ₗ[R] T i) :
    let b := (LinearMap.pi fun i : Subtype p ↦ a i).prod
      (LinearMap.pi fun i : {i // ¬p i} ↦ a i)
    (Module.Finite R (ker (LinearMap.pi a)) ∧
        Module.Finite R ((∀ i, T i) ⧸ range (LinearMap.pi a)) ↔
      Module.Finite R (ker b) ∧ Module.Finite R
        (((∀ i : Subtype p, T i) × (∀ i : {i // ¬p i}, T i)) ⧸ range b)) ∧
      (LinearMap.pi a).index = b.index := by
  classical
  intro b
  let e := LinearEquiv.piEquivPiSubtypeProd R p T
  have he : e.toLinearMap.comp (LinearMap.pi a) = b := by
    apply LinearMap.ext
    intro w
    rw [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.piEquivPiSubtypeProd_apply]
    rfl
  refine ⟨and_congr (Module.Finite.equiv_iff (kerEquivOfComp (g := b) (LinearEquiv.refl R W) e he))
    (Module.Finite.equiv_iff (cokerEquivOfComp (g := b) (LinearEquiv.refl R W) e he)), ?_⟩
  rw [← he, index_equiv_comp]

end LinearMap
