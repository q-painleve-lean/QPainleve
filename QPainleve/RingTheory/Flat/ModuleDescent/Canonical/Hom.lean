/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.ModuleDescent.Hom
import TauCeti.RingTheory.Flat.Amitsur.LinearMap
import TauCeti.LinearAlgebra.LinearMap.BaseChange

/-! # Maps between modules with canonical descent data -/

public section

open TensorProduct

namespace QPainleve.ModuleDescent

section

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N]

/-- An extended linear map commutes with the canonical coactions. -/
@[simp]
theorem compatibleHom_baseChange (S : Type*) [CommSemiring S] [Algebra R S] (f : M →ₗ[R] N) :
    (baseChange R S M).CompatibleHom (baseChange R S N) (f.baseChange S) := by
  rw [compatibleHom_iff]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul s x =>
    rw [LinearMap.baseChange_tmul, baseChange_coaction_tmul, baseChange_coaction_tmul,
      LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply, LinearMap.baseChange_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module.FaithfullyFlat R S]

/-- A map compatible with the canonical coactions descends to a unique
linear map on the original modules. -/
theorem CompatibleHom.existsUnique_baseChange_eq
    {g : S ⊗[R] M →ₗ[S] S ⊗[R] N}
    (hg : (baseChange R S M).CompatibleHom (baseChange R S N) g) :
    ∃! f : M →ₗ[R] N, f.baseChange S = g := by
  have H := (compatibleHom_iff _ _ _).mp hg
  obtain ⟨f, hf⟩ := LinearMap.exists_baseChange_eq_iff (g := g) |>.mpr (by
    intro m
    have he := H (1 ⊗ₜ[R] m)
    rw [baseChange_coaction_tmul, LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply] at he
    rw [baseChange_coaction] at he
    exact he)
  exact ⟨f, hf, fun _ h ↦ LinearMap.baseChange_injective (h.trans hf.symm)⟩

/-- Invertibility descends with the map. No finiteness of either module is
needed for the lifted equivalence. -/
theorem CompatibleHom.existsUnique_linearEquiv_baseChange_eq
    {g : S ⊗[R] M ≃ₗ[S] S ⊗[R] N}
    (hg : (baseChange R S M).CompatibleHom (baseChange R S N) g.toLinearMap) :
    ∃! f : M ≃ₗ[R] N, f.baseChange R S M N = g := by
  obtain ⟨f, hf, hu⟩ := hg.existsUnique_baseChange_eq
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
  have hbij : Function.Bijective f := LinearMap.baseChange_bijective_iff (A := S) (f := f) |>.mp
    (by rw [hf]; exact g.bijective)
  refine ⟨LinearEquiv.ofBijective f hbij, LinearEquiv.toLinearMap_injective hf, ?_⟩
  intro e he
  apply LinearEquiv.toLinearMap_injective
  exact hu e.toLinearMap (congrArg LinearEquiv.toLinearMap he)

end QPainleve.ModuleDescent
