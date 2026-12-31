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

/-- If the composite has range equal to the part of `U` reached by `f`, the preimage
of `U` is the sum of the range of the first map and the kernel of `f`. -/
theorem Submodule.comap_eq_range_sup_ker {R S T L M N : Type*}
    [Semiring R] [Semiring S] [Semiring T] {σ : R →+* S} {τ : S →+* T} {ρ : R →+* T}
    [RingHomCompTriple σ τ ρ] [RingHomSurjective σ] [RingHomSurjective τ] [RingHomSurjective ρ]
    [AddCommMonoid L] [Module R L] [AddCommGroup M] [Module S M] [AddCommMonoid N] [Module T N]
    {f : M →ₛₗ[τ] N} {g : L →ₛₗ[σ] M} {U : Submodule T N}
    (h : f.range ⊓ U = (f.comp g).range) : U.comap f = g.range ⊔ f.ker := by
  refine le_antisymm ?_ (sup_le ?_ (LinearMap.ker_le_comap _))
  · intro x hx
    obtain ⟨y, hy⟩ : f x ∈ (f.comp g).range := by
      rw [← h]
      exact ⟨LinearMap.mem_range_self _ _, hx⟩
    change f (g y) = f x at hy
    refine Submodule.mem_sup.mpr ⟨g y, LinearMap.mem_range_self _ _, x - g y, ?_,
      by rw [add_comm, sub_add_cancel]⟩
    rw [LinearMap.mem_ker, sub_eq_add_neg, map_add, ← hy, ← map_add, add_neg_cancel, map_zero]
  · rw [← Submodule.map_le_iff_le_comap, ← LinearMap.range_comp, ← h]
    exact inf_le_right
