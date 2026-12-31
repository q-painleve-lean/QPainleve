/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Pure.Basic
import QPainleve.LinearAlgebra.Quotient.Prod.Basic
import TauCeti.RingTheory.Flat.Pi

/-! # Pure linear maps and submodules -/

public section

open scoped TensorProduct

/-- Tensoring with a generator of a pure copy of the ground ring is injective
on every module. -/
theorem LinearMap.IsPure.injective_tmul {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {e : M} (hp : (LinearMap.toSpanSingleton R M e).IsPure)
    (T : Type*) [AddCommGroup T] [Module R T] :
    Function.Injective fun t : T ↦ t ⊗ₜ[R] e := by
  have hi := (hp.lTensor_injective T).comp (TensorProduct.rid R T).symm.injective
  simpa only [Function.comp_def, TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul,
    LinearMap.toSpanSingleton_apply, one_smul] using hi

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A quotient flat over the base makes the inclusion pure over the base,
without assuming that the ambient module is flat. -/
theorem Submodule.isPure_subtype_restrictScalars_of_flat_quotient
    {A : Type*} [Ring A] [SMul R A] [Module A M] [IsScalarTower R A M]
    (P : Submodule A M) [Module.Flat R (M ⧸ P)] :
    (P.subtype.restrictScalars R).IsPure :=
  LinearMap.isPure_of_exact_of_flat (g := P.mkQ.restrictScalars R)
    P.subtype_injective (LinearMap.exact_subtype_mkQ P) P.mkQ_surjective

/-- The image of a pure map is a pure submodule. -/
theorem LinearMap.IsPure.range_subtype {N : Type*} [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} (h : f.IsPure) : f.range.subtype.IsPure := by
  let e := LinearEquiv.ofInjective f h.injective
  have he : f.range.subtype = f ∘ₗ e.symm.toLinearMap :=
    LinearMap.ext fun x ↦ (LinearEquiv.ofInjective_symm_apply _ x).symm
  rw [he]
  exact h.comp e.symm.isPure

/-- The extension of a pure submodule is pure over every coefficient algebra. -/
theorem Submodule.isPure_subtype_baseChange (S : Type*) [CommRing S] [Algebra R S]
    {U : Submodule R M} (h : U.subtype.IsPure) :
    (U.baseChange S).subtype.IsPure (M := ↥(U.baseChange S)) :=
  (h.baseChange S).range_subtype

namespace Submodule

variable {ι : Type*} {P : ι → Submodule R M}
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ))

open LinearMap

include hs in
/-- Surjectivity with flat target makes the intersection a pure submodule. -/
theorem isPure_iInf_of_surjective_pi_mkQ [Module.Flat R (∀ i, M ⧸ P i)] :
    (⨅ i, P i).subtype.IsPure := by
  refine isPure_of_exact_of_flat (injective_subtype _) ?_ hs
  rw [LinearMap.exact_iff, ker_pi, range_subtype]
  exact iInf_congr fun _ ↦ ker_mkQ _

/-- Flatness of the two quotients makes the intersection a pure submodule
when the two submodules span. -/
theorem isPure_inf_of_sup_eq_top {U V : Submodule R M} (h : U ⊔ V = ⊤)
    [Module.Flat R (M ⧸ U)] [Module.Flat R (M ⧸ V)] :
    (U ⊓ V).subtype.IsPure := by
  refine isPure_of_exact_of_flat (injective_subtype _) ?_ ((surjective_prod_mkQ_iff U V).mpr h)
  rw [LinearMap.exact_iff, ker_prod, range_subtype, ker_mkQ, ker_mkQ]

end Submodule
