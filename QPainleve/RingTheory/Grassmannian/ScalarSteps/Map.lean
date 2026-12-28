/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import TauCeti.Algebra.Module.Equiv.Basic
public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Exchange

/-! # Transport of adjacent scalar steps along isomorphisms -/

public noncomputable section

open LinearMap
open scoped Module.Grassmannian

namespace Module.Grassmannian

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {s r : ℕ}
    {T : End R M} {a b : R}

variable {N : Type*} [AddCommGroup N] [Module R N] {U : End R N}
    (e : M ≃ₗ[R] N) (he : Function.Semiconj e T U)

include he

/-- An intertwining isomorphism preserves the full incidence conditions. -/
theorem HasScalarSteps.congr {P : G(s, M; R)} (hp : P.HasScalarSteps T a b) :
    (e.grassmannianCongr P).HasScalarSteps U a b := by
  rw [iff_range_ker] at hp ⊢
  rw [LinearEquiv.toSubmodule_grassmannianCongr_apply,
    ← e.map_range_of_intertwine e (T - b • 1) (U - b • 1) (fun x ↦ by simp [he x]),
    ← e.map_ker_of_intertwine e (T - a • 1) (U - a • 1) (fun x ↦ by simp [he x])]
  exact ⟨Submodule.map_mono hp.1, Submodule.map_mono hp.2⟩

namespace CanExchange

theorem congr (h : CanExchange T a b r s) : CanExchange U a b r s := by
  rw [iff_isUnit_or_range] at h
  rcases h with hu | ⟨P, heq⟩ | ⟨Q, heq⟩
  · exact of_isUnit hu
  · exact of_range_eq (P := e.grassmannianCongr P) (by
      rw [← e.map_range_of_intertwine e (T - b • 1) (U - b • 1) (fun x ↦ by simp [he x]),
        heq, LinearEquiv.toSubmodule_grassmannianCongr_apply])
  · exact of_range_eq_left (Q := e.grassmannianCongr Q) (by
      rw [← e.map_range_of_intertwine e (T - a • 1) (U - a • 1) (fun x ↦ by simp [he x]),
        heq, LinearEquiv.toSubmodule_grassmannianCongr_apply])

variable [Module.Finite R M] [Module.Projective R M]
    (hd : ∀ p, rankAtStalk (R := R) M p = s + r) (h : CanExchange T a b r s)

/-- Exchanging factors commutes with every isomorphism of the two-step interval. -/
theorem exchange_congr (P : {P : G(s, M; R) // P.HasScalarSteps T a b}) :
    letI := Module.Finite.equiv e
    letI := Module.Projective.of_equiv e
    e.grassmannianCongr (h.exchange hd P).val =
      ((h.congr e he).exchange (by rw [← rankAtStalk_eq_of_equiv e]; exact hd)
        ⟨e.grassmannianCongr P.val, P.property.congr e he⟩).val := by
  let := Module.Finite.equiv e
  let := Module.Projective.of_equiv e
  rw [eq_comm, exchange_eq_iff]
  exact (h.exchange hd P).property.congr e he

end CanExchange

end Module.Grassmannian
