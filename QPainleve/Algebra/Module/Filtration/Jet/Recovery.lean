/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Submodule.PolynomialDenominators
public import QPainleve.Algebra.Module.Filtration.Jet.Scalar
import QPainleve.Algebra.Module.Submodule.Directed.Basic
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

include ha ht in
/-- Inside any invariant submodule contained in the union of the steps,
each jet can be represented in the intersection with the denominator
submodule. No exhaustiveness outside this submodule is needed. -/
theorem inf_sup_inf_eq_of_mem_invtSubmodule {D : Submodule R M} (hd : D ∈ T.invtSubmodule)
    (he : D ≤ ⨆ j, F j) (n : ℤ) :
    D ⊓ F n ⊔ D ⊓ H = D := by
  rw [End.mem_invtSubmodule_iff_forall_mem_of_mem] at hd
  let G (j : ℤ) := (F j).comap D.subtype
  have ha' : Antitone G := fun _ _ h ↦ comap_mono (ha h)
  have he' : ⨆ j, G j = ⊤ := by
    rw [← comap_iSup_of_directed D.subtype ha.directed_le, comap_subtype_eq_top]
    exact he
  have ht' (j) : (G j).map (T.restrict hd) ≤ G (j + 1) := by
    apply map_le_iff_le_comap.mpr
    exact fun _ hx ↦ ht j (mem_map_of_mem hx)
  have hh : (H.comap D.subtype).HasPolynomialDenominators (T.restrict hd) := by
    refine hasPolynomialDenominators_iff.mpr fun x ↦ ?_
    obtain ⟨p, hp, hx⟩ := hasPolynomialDenominators_iff.mp h x
    exact ⟨p, hp, by rw [mem_comap, subtype_apply, End.coe_aeval_restrict_apply]; exact hx⟩
  have hsup := congrArg (map D.subtype) (hh.sup_eq_top ha' he' ht' n)
  simpa only [G, map_sup, map_comap_subtype, map_top, range_subtype] using hsup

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
