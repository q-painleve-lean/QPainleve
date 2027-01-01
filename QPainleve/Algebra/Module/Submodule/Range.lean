/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.DFinsupp

/-! # Ranges of linear maps and their sums -/

public section

namespace LinearMap

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] {P : Submodule R M} {Q : Submodule R N}

/-- The range restriction sends the source step into the induced target
step precisely when the original map preserves those steps. -/
@[simp] theorem map_rangeRestrict_le_comap_subtype_iff (f : M →ₗ[R] N) :
    P.map f.rangeRestrict ≤ Q.comap (range f).subtype ↔ P.map f ≤ Q := by
  rw [← Submodule.map_le_iff_le_comap, ← Submodule.map_comp]
  rfl

end LinearMap

/-- An element belongs to the supremum of the ranges selected by `p` if and only if it is
a finite sum of values of the selected semilinear maps. -/
theorem Submodule.mem_biSup_range_iff {I R R₂ M : Type*} [Semiring R] [Semiring R₂]
    {σ : R →+* R₂} [RingHomSurjective σ] [AddCommMonoid M] [Module R₂ M]
    {N : I → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, N i →ₛₗ[σ] M) (p : I → Prop) (x : M) :
    x ∈ ⨆ i, ⨆ (_ : p i), (f i).range ↔
      ∃ (u : Finset I), (∀ i ∈ u, p i) ∧ ∃ y : ∀ i, N i, ∑ i ∈ u, f i (y i) = x := by
  classical
  constructor
  · intro hx
    obtain ⟨g, hg, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx
    have hg' (i : I) : g i ∈ (f i).range :=
      (iSup_const_le : (⨆ (_ : p i), (f i).range) ≤ (f i).range) (hg i)
    choose y hy using hg'
    refine ⟨g.support, ?_, y, by simp only [hy, Finsupp.sum]⟩
    intro i hi
    by_contra h
    have hgi := hg i
    simp [h, Finsupp.mem_support_iff.mp hi] at hgi
  · rintro ⟨u, hu, y, rfl⟩
    exact Submodule.sum_mem _ fun i hi ↦
      mem_iSup_of_mem i (mem_iSup_of_mem (hu i hi) (LinearMap.mem_range_self _ _))

/-- If `V` maps onto the part of `U` reached by `f`, the preimage of `U` is the
sum of `V` and the kernel. Only the source needs subtraction. -/
theorem Submodule.comap_eq_sup_ker {S T M N : Type*}
    [Semiring S] [Semiring T] {τ : S →+* T} [RingHomSurjective τ]
    [AddCommGroup M] [Module S M] [AddCommMonoid N] [Module T N]
    {f : M →ₛₗ[τ] N} {V : Submodule S M} {U : Submodule T N}
    (h : f.range ⊓ U = V.map f) : U.comap f = V ⊔ f.ker := by
  refine le_antisymm ?_ (sup_le (Submodule.map_le_iff_le_comap.mp (h.ge.trans inf_le_right))
    (LinearMap.ker_le_comap _))
  intro x hx
  obtain ⟨y, hy, he⟩ : f x ∈ V.map f := by
    rw [← h]
    exact ⟨LinearMap.mem_range_self _ _, hx⟩
  refine Submodule.mem_sup.mpr ⟨y, hy, x - y, ?_, by rw [add_comm, sub_add_cancel]⟩
  rw [LinearMap.mem_ker, sub_eq_add_neg, map_add, ← he, ← map_add, add_neg_cancel, map_zero]

open Submodule in
/-- An interval covered by the range modulo its lower endpoint is
recovered by taking the image of the preimage and adding that endpoint. -/
theorem Submodule.sup_map_comap_eq_of_le_sup_range {R S V W : Type*} [Semiring R] [Ring S]
    [AddCommMonoid V] [AddCommGroup W] [Module R V] [Module S W]
    {σ : R →+* S} [RingHomSurjective σ]
    {P Q : Submodule S W} (g : V →ₛₗ[σ] W) (h : Q ≤ P) (hp : P ≤ Q ⊔ g.range) :
    Q ⊔ (P.comap g).map g = P := by
  rw [map_comap_eq, ← sup_inf_assoc_of_le _ h, inf_eq_right.mpr hp]
