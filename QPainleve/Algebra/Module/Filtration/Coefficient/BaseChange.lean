/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Coefficient.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Subquotient

/-! # Characterizing a filtration coefficient after scalar extension -/

public section

open Submodule TensorProduct

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {F : ℤ → Submodule R M} {f : Module.End R M} {c : ℤ → R} {m : ℤ}
    (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    (hc : ∀ i ≤ m, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    (hu : ∀ i < m, IsUnit (c m - c i))

/-- The extension of a filtration coefficient is characterized on tensors
by the projection on the step and equivariance for the original operator.
Only the numerator needs to stay embedded. -/
theorem eq_baseChange_filtrationCoeff {S : Type*} [CommRing S] [Algebra R S]
    (hi : Function.Injective ((F m).subtype.lTensor S))
    (g : S ⊗[R] M →ₗ[S] ((F m).baseChange S).Subquotient ((F (m + 1)).baseChange S))
    (hg : ∀ (x : F m), g (1 ⊗ₜ[R] x.val) =
      Submodule.Quotient.mk ⟨1 ⊗ₜ[R] x.val, tmul_mem_baseChange_of_mem 1 x.property⟩)
    (he : ∀ (x : M), g (1 ⊗ₜ[R] f x) = algebraMap R S (c m) • g (1 ⊗ₜ[R] x)) :
    g = (baseChangeSubquotientEquiv hi (.inl (hF (show m ≤ m + 1 by omega)))).toLinearMap ∘ₗ
      (filtrationCoeff hF hex hc hu).baseChange S := by
  let e := baseChangeSubquotientEquiv hi (.inl (hF (show m ≤ m + 1 by omega)))
  let G := e.symm.toLinearMap ∘ₗ g
  have H : G.restrictScalars R ∘ₗ TensorProduct.mk R S M 1 =
      TensorProduct.mk R S _ 1 ∘ₗ filtrationCoeff hF hex hc hu := by
    apply eq_of_apply_eq_smul_of_eqOn_filtration hF hex hu (fun n hn ↦ hc n hn.le)
    · intro x
      simp only [G, LinearMap.comp_apply, LinearMap.restrictScalars_apply, mk_apply,
        LinearEquiv.coe_toLinearMap, he]
      rw [map_smul, algebraMap_smul]
    · intro x
      rw [LinearMap.comp_apply, filtrationCoeff_apply_end, map_smul, LinearMap.comp_apply]
    · intro x hx
      simp only [G, LinearMap.comp_apply, LinearMap.restrictScalars_apply, mk_apply,
        LinearEquiv.coe_toLinearMap, hg ⟨x, hx⟩, filtrationCoeff_apply_coe hF hex hc hu ⟨x, hx⟩]
      rw [LinearEquiv.symm_apply_eq, baseChangeSubquotientEquiv_tmul_mk]
  ext x
  apply e.symm.injective
  change G (1 ⊗ₜ[R] x) = e.symm (e _)
  rw [LinearEquiv.symm_apply_apply, mk_apply, LinearMap.baseChange_tmul]
  exact DFunLike.congr_fun H x

end Module.End
