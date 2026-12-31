/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Bilinear
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-! # Kernels and evaluation of bilinear maps after scalar extension -/

public section

open Function TensorProduct

namespace LinearMap

/-- Projective scalar extension preserves the kernel in the first argument of a
bilinear map, even when the second module is infinitely generated. -/
theorem ker_baseChange₂_of_projective {R : Type*} [CommRing R]
    {L M N : Type*} [AddCommGroup L] [Module R L] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] (S : Type*) [CommRing S] [Algebra R S]
    [Module.Projective R S] (f : L →ₗ[R] M →ₗ[R] N) :
    ker (f.baseChange₂ S) = (ker f).baseChange S := by
  have hk : ker f = ⨅ m, ker (f.flip m) := by
    ext x
    simp only [Submodule.mem_iInf, mem_ker, LinearMap.ext_iff, flip_apply, LinearMap.zero_apply]
  rw [hk, Submodule.baseChange_iInf_of_projective]
  ext z
  simp only [mem_ker, Submodule.mem_iInf, ← ker_baseChange_of_flat]
  have he (m : M) : (f.flip m).baseChange S z =
      f.baseChange₂ S z ((1 : S) ⊗ₜ[R] m) := by
    rw [← flip_apply, flip_baseChange₂, baseChange₂_tmul, one_smul]
  simp_rw [he]
  exact ⟨fun hz m ↦ by rw [hz, LinearMap.zero_apply], fun hz ↦ LinearMap.ext_one_tmul hz⟩

variable {R M N V W : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] (d : M →ₗ[R] N) (b : M →ₗ[R] V →ₗ[R] W)
    (S T : Type*) [CommSemiring S] [CommSemiring T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T]

/-- Restricting the first variable to a submodule and extending scalars
tests precisely the vectors in its extended image. -/
theorem exists_baseChange₂_comp_subtype_apply_iff (P : Submodule R M)
    (S : Type*) [CommSemiring S] [Algebra R S]
    (p : (S ⊗[R] V →ₗ[S] S ⊗[R] W) → Prop) :
    (∃ x, p ((b.comp P.subtype).baseChange₂ S x)) ↔ ∃ x ∈ P.baseChange S,
      p (b.baseChange₂ S x) := by
  have he : range (P.subtype.baseChange S) = P.baseChange S := by
    rw [range_baseChange, Submodule.range_subtype]
  rw [baseChange₂_comp, ← he]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨_, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx⟩⟩

/-- If the kernel commutes with the second extension, one can test for
an isomorphism over the top ring using parameters in the extension of
the intermediate solution module. -/
theorem exists_bijective_baseChange₂_apply_ker_iff
    (hk : ker ((d.baseChange S).baseChange T) = (ker (d.baseChange S)).baseChange T) :
    (∃ x, Bijective (((b.baseChange₂ S).comp (ker (d.baseChange S)).subtype).baseChange₂ T x)) ↔
      ∃ x ∈ ker (d.baseChange T), Bijective (b.baseChange₂ T x) := by
  rw [exists_baseChange₂_comp_subtype_apply_iff _ _ _ (fun f ↦ Bijective f), ← hk,
    baseChange_baseChange, LinearEquiv.ker_comp, ker_comp]
  let e := AlgebraTensorModule.cancelBaseChange R S T T M
  rw [e.surjective.exists (p := fun x ↦ x ∈ ker (d.baseChange T) ∧ Bijective (b.baseChange₂ T x))]
  simp only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    bijective_baseChange₂_baseChange₂_apply_iff, e]

end LinearMap
