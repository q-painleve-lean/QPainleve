/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Denominator.UnitConstant
public import QPainleve.Algebra.Module.Filtration.Jet.Scalar
import TauCeti.LinearAlgebra.End.Aeval

/-! # Recovering filtrations from jets on a submodule -/

public section

open Polynomial Module

namespace Submodule.HasPolynomialDenominators

section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {H : Submodule R M} {T : End R M}
    {F : ℤ → Submodule R M} (h : H.HasPolynomialDenominators T)
    (ha : Antitone F) (hex : ⨆ j, F j = ⊤) (ht : ∀ j, (F j).map T ≤ F (j + 1))

include h

include ha hex ht in
/-- Each jet has a representative in `H` when `T` strictly raises the filtration.
Consequently inclusion induces an isomorphism on every interval via
`Submodule.infSubquotientEquivOfLeSup`. -/
theorem sup_eq_top (n : ℤ) : F n ⊔ H = ⊤ :=
  sup_eq_top_of_exists_aeval_mem (c := fun _ ↦ 0) (T := T) ha hex
    (fun j _ x hx ↦ by simpa only [zero_smul, sub_zero] using ht j (mem_map_of_mem hx))
    (fun _ _ x _ ↦ hasPolynomialDenominators_iff.mp h x)

include ha hex ht in
/-- Membership in any step is determined by its intersection with `H`
and the endomorphism. The right side uses only the restricted step. -/
theorem mem_iff_exists_aeval_mem_inf (x : M) (n : ℤ) :
    x ∈ F n ↔ ∃ p : R[X], IsUnit (p.eval 0) ∧ aeval T p x ∈ F n ⊓ H := by
  constructor
  · intro hm
    obtain ⟨p, hp, hh⟩ := hasPolynomialDenominators_iff.mp h x
    exact ⟨p, hp, (Module.End.aeval_mem_iff_of_isUnit_eval_zero ha hex ht hp x n).mpr hm, hh⟩
  · rintro ⟨p, hp, hm⟩
    exact (Module.End.aeval_mem_iff_of_isUnit_eval_zero ha hex ht hp x n).mp hm.1

end

/-- A semilinear intertwiner carries an invariant submodule into a target
step if it does so on its intersection with `H`. No target denominator
condition is needed. -/
theorem le_comap_iff_inf_le_comap
    {R S M N : Type*} [CommSemiring R] [CommRing S] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module S N] {H P : Submodule R M} {T : End R M}
    (h : H.HasPolynomialDenominators T) {σ : R →+* S} {f : M →ₛₗ[σ] N} {U : End S N}
    {G : ℤ → Submodule S N} (hf : U.comp f = f.comp T) (hp : P ≤ P.comap T)
    (hg : Antitone G) (he : ⨆ j, G j = ⊤) (hu : ∀ j, (G j).map U ≤ G (j + 1))
    (n : ℤ) : P ≤ (G n).comap f ↔ P ⊓ H ≤ (G n).comap f := by
  refine ⟨fun hm ↦ inf_le_left.trans hm, fun hm x hx ↦ ?_⟩
  obtain ⟨p, hp₀, hh⟩ := hasPolynomialDenominators_iff.mp h x
  have hy := aeval_apply_smul_mem_of_le_comap hx p T hp
  have hσ : IsUnit ((p.map σ).eval 0) := by
    rw [eval_zero_map]
    exact hp₀.map σ
  apply (Module.End.aeval_mem_iff_of_isUnit_eval_zero hg he hu hσ (f x) n).mp
  rw [← LinearMap.comp_apply, Module.End.aeval_map_comp_of_comp_eq hf]
  exact hm ⟨hy, hh⟩

end Submodule.HasPolynomialDenominators
