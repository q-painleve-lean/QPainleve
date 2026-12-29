/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import TauCeti.LinearAlgebra.LinearMap.Comp

/-!
# Indices of composites and localization

For a string of maps with finite kernels and cokernels, the index of the
composite is the sum of the indices. When the composite acts as multiplication
by a parameter, its index can be computed on the image in the localization.
This removes the torsion without requiring the original module to be finite.
-/

public section

open Function Module Submodule

namespace LinearMap

variable {K : Type*} [DivisionRing K]

private theorem finite_index_step {A B C : Type*}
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
    exact finite_index_step (f 0) _ (hk 0) (hc 0) h₁ h₂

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

namespace IsLocalizedModule.Away

open LinearMap

variable {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (p : M →ₗ[R] N) (s : R) [IsLocalizedModule.Away s p]

/-- Multiplication by the parameter is surjective on the localization image
exactly when the original map already reaches every fraction. -/
theorem surjective_smul_range_iff :
    Surjective (fun y : range p ↦ s • y) ↔ Surjective p := by
  have hb : Bijective (fun y : N ↦ s • y) :=
    (Module.End.isUnit_iff _).mp (isUnit_algebraMap p s)
  constructor
  · intro h y
    obtain ⟨n, x, hx⟩ := surj p s y
    induction n generalizing x with
    | zero => exact ⟨x, by simpa using hx.symm⟩
    | succ n ih =>
      obtain ⟨⟨z, w, rfl⟩, hw⟩ := h (p.rangeRestrict x)
      rw [pow_succ', mul_smul] at hx
      exact ih w (hb.injective (hx.trans (congrArg Subtype.val hw.symm)))
  · intro h y
    obtain ⟨z, hz⟩ := hb.surjective y
    exact ⟨⟨z, h z⟩, Subtype.ext hz⟩

variable (K : Type*) [Field K] [Algebra K R]
    [Module K N] [IsScalarTower K R N]

private theorem injective_lsmul_range :
    Injective (Algebra.lsmul K K (range p) s) := by
  intro x y he
  exact Subtype.ext (((Module.End.isUnit_iff _).mp (isUnit_algebraMap p s)).injective
    (congrArg Subtype.val he))

include K s in
/-- A localization whose image is finite-dimensional is already surjective:
an injective parameter on the image acts bijectively there. -/
theorem surjective_of_finite_range [Module.Finite K (range p)] : Surjective p :=
  (surjective_smul_range_iff p s).mp <|
    LinearMap.injective_iff_surjective.mp (injective_lsmul_range p s K)

/-- The cokernel minus kernel before localization equals the cokernel dimension
on the torsion-free image. The latter is finite even if the image is infinite. -/
theorem neg_index_lsmul [Module K M] [IsScalarTower K R M]
    [Module.Finite K (ker (p.restrictScalars K))]
    [Module.Finite K (ker (Algebra.lsmul K K M s))]
    [Module.Finite K (M ⧸ range (Algebra.lsmul K K M s))] :
    Module.Finite K (range p ⧸ range (Algebra.lsmul K K (range p) s)) ∧
      -(Algebra.lsmul K K M s).index =
        finrank K (range p ⧸ range (Algebra.lsmul K K (range p) s)) := by
  let q := p.rangeRestrict.restrictScalars K
  have : Module.Finite K (ker q) := by
    rw [show ker q = ker (p.restrictScalars K) by ext; simp [q]]
    infer_instance
  have h : q ∘ₗ Algebra.lsmul K K M s = Algebra.lsmul K K (range p) s ∘ₗ q := by
    ext x
    exact map_smul p s x
  obtain ⟨_, hc, hi⟩ := finite_and_index_eq_of_surjective_intertwiner
    (show Surjective q from p.surjective_rangeRestrict) h
  exact ⟨hc, by rw [hi, index_of_injective (injective_lsmul_range p s K), neg_neg]⟩

end IsLocalizedModule.Away
