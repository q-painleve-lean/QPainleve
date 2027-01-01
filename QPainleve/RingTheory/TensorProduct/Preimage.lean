/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Detecting the image of scalar extension by an intermediate span

Suppose `B` and `C` are algebras over `A` mapping to `D`. If
`A → B → D/C → 0` is exact, then the image of any module in its
extension to `B` is detected by membership in the `C`-span over `D`.
Right exactness suffices even for modules with torsion.
-/

public section

open LinearMap TensorProduct

namespace IsBaseChange

variable {A B C D M N P : Type*} [CommRing A] [CommRing B] [CommSemiring C] [CommRing D]
    [Algebra A B] [Algebra B D] [Algebra A D] [IsScalarTower A B D] [Algebra C D]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module B N]
    [IsScalarTower A B N] [AddCommGroup P] [Module B P] [Module D P]
    [Module C P] [IsScalarTower B D P] [IsScalarTower C D P]
    {i : M →ₗ[A] N} {f : N →ₗ[B] P} (hi : IsBaseChange B i) (hf : IsBaseChange D f)

include hi hf

/-- A surjective test on the scalars which detects the image of `A`
in `B` and kills the image of `C` in `D` detects membership in the
original module after extension. -/
theorem mem_range_iff_mem_span_of_exact
    {Q : Type*} [AddCommGroup Q] [Module A Q] (q : D →ₗ[A] Q)
    (hc : ∀ c : C, q (algebraMap C D c) = 0)
    (he : Function.Exact (Algebra.linearMap A B)
      (q ∘ₗ (Algebra.linearMap B D).restrictScalars A))
    (hs : Function.Surjective (q ∘ₗ (Algebra.linearMap B D).restrictScalars A)) (x : N) :
    x ∈ range i ↔ f x ∈ Submodule.span C (Set.range (f ∘ i)) := by
  constructor
  · rintro ⟨m, rfl⟩
    exact Submodule.subset_span ⟨m, rfl⟩
  let := Module.compHom P (algebraMap A B)
  have : IsScalarTower A B P := IsScalarTower.of_compHom A B P
  have := IsScalarTower.to₁₃₄ A B D P
  let e := (hi.comp hf).equiv
  have hz (y : P) (hy : y ∈ Submodule.span C (Set.range (f ∘ i))) :
      ∀ c : C, rTensor M q (e.symm (c • y)) = 0 := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, rfl⟩ := hy
      intro c
      have h : e (algebraMap C D c ⊗ₜ[A] m) = c • (f ∘ i) m := by
        unfold e
        rw [ equiv_tmul, IsScalarTower.algebraMap_smul]
        rfl
      rw [← h, LinearEquiv.symm_apply_apply, rTensor_tmul, hc, zero_tmul]
    | zero => simp
    | add x y _ _ hx hy => intro c; rw [smul_add, map_add, map_add, hx, hy, zero_add]
    | smul a y _ hy => intro c; rw [← mul_smul]; exact hy _
  intro hx
  have h := hz _ hx 1
  rw [one_smul] at h
  have hnat (u : B ⊗[A] M) :
      f (hi.equiv u) = e (rTensor M ((Algebra.linearMap B D).restrictScalars A) u) := by
    induction u using TensorProduct.inductionOn with
    | tmul b m =>
      rw [equiv_tmul, map_smul, rTensor_tmul, restrictScalars_apply, Algebra.linearMap_apply]
      simp only [e, equiv_tmul, IsScalarTower.algebraMap_smul, comp_apply, restrictScalars_apply]
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  rw [← hi.equiv.apply_symm_apply x, hnat, LinearEquiv.symm_apply_apply,
    ← rTensor_comp_apply, rTensor_exact M he hs] at h
  obtain ⟨u, hu⟩ := h
  refine ⟨(TensorProduct.lid A M) u, ?_⟩
  conv_rhs => rw [← hi.equiv.apply_symm_apply x, ← hu]
  clear hu
  induction u using TensorProduct.inductionOn with
  | tmul a m =>
    rw [lid_tmul, map_smul, rTensor_tmul, equiv_tmul, Algebra.linearMap_apply,
      IsScalarTower.algebraMap_smul]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]

end IsBaseChange
