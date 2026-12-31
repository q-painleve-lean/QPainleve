/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.ScalarJets
public import QPainleve.Algebra.Module.Submodule.PolynomialDenominators
import TauCeti.LinearAlgebra.End.Aeval
import QPainleve.Algebra.Module.Filtration.Grade.Interval

/-! # Recovering filtrations from jets on a submodule -/

public section

open Polynomial Module

/-- If an operator acts surjectively on each interval ending at the cut,
finite generation of the lower grades suffices to clear denominators.
-/
theorem Submodule.hasPolynomialDenominators_of_finite_grades
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {F : ℤ → Submodule R M} {T : End R M} {r : ℤ} (ha : Antitone F) (hex : ⨆ j, F j = ⊤)
    (ht : ∀ j, j ≤ r → (F j).map T ≤ F j ∧ F j ≤ (F j).map T ⊔ F r)
    (hf : ∀ j, j < r → Module.Finite R ((F j).Subquotient (F (j + 1)))) :
    (F r).HasPolynomialDenominators T := by
  refine hasPolynomialDenominators_of_finite_subquotient
    (map_le_iff_le_comap.mp (ht r le_rfl).1) fun x ↦ ?_
  obtain ⟨j, hx⟩ := (mem_iSup_of_directed F ha.directed_le (x := x)).mp
    (by rw [hex]; exact mem_top)
  have he := ht (min j r) (min_le_right j r)
  refine ⟨F (min j r), ha (min_le_left j r) hx, map_le_iff_le_comap.mp he.1,
    he.2, ?_⟩
  exact finite_filtrationInterval (fun _ _ _ ↦ ha (by omega)) (min_le_right j r)
    (fun k _ hk ↦ hf k hk)

/-- A polynomial invertible at zero preserves and reflects every step
of an exhaustive filtration strictly raised by the endomorphism. -/
theorem Module.End.aeval_mem_iff_of_isUnit_eval_zero
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {F : ℤ → Submodule R M} {T : End R M} (ha : Antitone F) (hex : ⨆ j, F j = ⊤)
    (ht : ∀ j, (F j).map T ≤ F (j + 1)) {p : R[X]} (hp : IsUnit (p.eval 0)) (x : M) (n : ℤ) :
    aeval T p x ∈ F n ↔ x ∈ F n := by
  obtain ⟨l, hx⟩ := (Submodule.mem_iSup_of_directed F ha.directed_le (x := x)).mp
    (by rw [hex]; exact Submodule.mem_top)
  exact Module.End.aeval_mem_iff_of_isUnit_eval (c := fun _ ↦ 0) ha hx
    (fun _ hy ↦ ha (by omega : n ≤ n + 1) (ht n (Submodule.mem_map_of_mem hy)))
    (fun j _ _ _ hy ↦ by
      simpa only [zero_smul, sub_zero] using ht j (Submodule.mem_map_of_mem hy))
    (fun _ _ _ ↦ hp)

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
